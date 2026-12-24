//! Simulated annealing (heuristic: finds examples, proves nothing).
//!   anneal h N SECONDS SEED   H on N vertices, edge-maximal nontraceable;
//!                             cost = vertices that are no leaf of a <=3-leaf tree
//!   anneal g N SECONDS SEED   G on N vertices, edge-maximal without a Hamiltonian
//!                             0-1 path; cost = triples that are no leaf set
//! An optional 5th argument a,c1,c2,... fixes a spanning skeleton that is never
//! removed: a path on a vertices (in mode g it runs from 0 to 1) and disjoint cycles
//! on c1, c2, ... vertices. By the 2-matching bound in REPORT.md every example of
//! order below 20 contains such a skeleton with at least one cycle.
//! Prints the best cost per thread and every distinct cost-0 graph found.
use leafconn::{dp, graph::Graph, rng::Rng};
use rayon::prelude::*;
use std::collections::HashSet;
use std::time::Instant;

struct Search {
    join: bool,
    w: dp::Work,
    tx: Vec<u32>,
    ty: Vec<u32>,
}

impl Search {
    /// Rows of pairs that must stay non-adjacent, or None if a path already exists.
    fn blocked(&mut self, g: &Graph) -> Option<[u32; 32]> {
        if self.join {
            if self.w.traceable(g) {
                return None;
            }
            return Some(dp::completing_pairs(g, self.w.any_table()));
        }
        dp::from_source(g, 0, &mut self.tx);
        if self.tx[g.full() as usize] >> 1 & 1 == 1 {
            return None;
        }
        dp::from_source(g, 1, &mut self.ty);
        Some(dp::completing_pairs_xy(g, &self.tx, &self.ty))
    }
    /// Add random edges until edge-maximal.
    fn saturate(&mut self, g: &mut Graph, r: &mut Rng) {
        loop {
            let b = self.blocked(g).expect("path created");
            let mut c = vec![];
            for u in 0..g.n {
                for v in u + 1..g.n {
                    if !g.has(u, v) && b[u] >> v & 1 == 0 {
                        c.push((u, v));
                    }
                }
            }
            if c.is_empty() {
                return;
            }
            let (u, v) = c[r.below(c.len())];
            g.add(u, v);
        }
    }
    fn cost(&mut self, g: &Graph) -> usize {
        if self.join {
            // a cut vertex is never a leaf; weight it, or the search settles for one
            let bad = self.w.unleafable(g);
            (0..g.n)
                .filter(|v| bad >> v & 1 == 1)
                .map(|v| if g.components(g.full() & !(1 << v)) > 1 { 6 } else { 1 })
                .sum()
        } else { dp::bad_triples(g).len() }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (n, secs, seed): (usize, f64, u64) = (a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap());
    let mut sk = Graph::empty(n);
    if let Some(parts) = a.get(5) {
        let p: Vec<usize> = parts.split(',').map(|x| x.parse().unwrap()).collect();
        assert_eq!(p.iter().sum::<usize>(), n);
        // vertex order along the skeleton; in mode g the path is 0, 2, 3, ..., 1
        let mut order: Vec<usize> = (0..n).collect();
        if a[1] == "g" {
            order.remove(1);
            order.insert(p[0] - 1, 1);
        }
        let mut at = 0;
        for (i, &k) in p.iter().enumerate() {
            for j in 1..k {
                sk.add(order[at + j - 1], order[at + j]);
            }
            if i > 0 {
                sk.add(order[at], order[at + k - 1]);
            }
            at += k;
        }
    }
    let start = Instant::now();
    let threads = rayon::current_num_threads();
    let res: Vec<(usize, u64, String, HashSet<String>)> = (0..threads as u64)
        .into_par_iter()
        .map(|t| {
            let mut r = Rng::new(seed * 1000 + t + 1);
            let mut s = Search { join: a[1] == "h", w: Default::default(), tx: vec![], ty: vec![] };
            let (mut best, mut arg, mut found, mut steps) = (usize::MAX, String::new(), HashSet::new(), 0u64);
            while start.elapsed().as_secs_f64() < secs {
                let mut g = sk;
                s.saturate(&mut g, &mut r);
                let mut c = s.cost(&g);
                let scale = if s.join { 1.0 } else { n as f64 };
                for i in 0..4000 {
                    if start.elapsed().as_secs_f64() >= secs {
                        break;
                    }
                    let temp = scale * (0.8 * (1.0 - i as f64 / 4000.0) + 0.05);
                    let mut h = g;
                    for _ in 0..1 + r.below(4) {
                        let (u, v) = (r.below(n), r.below(n));
                        if u != v && h.has(u, v) && !sk.has(u, v) {
                            h.del(u, v);
                        }
                    }
                    s.saturate(&mut h, &mut r);
                    let d = s.cost(&h);
                    steps += 1;
                    if d <= c || r.unit() < (-((d - c) as f64) / temp).exp() {
                        (g, c) = (h, d);
                    }
                    if c < best {
                        (best, arg) = (c, g.to_g6());
                    }
                    if c == 0 {
                        found.insert(g.to_g6());
                        break;
                    }
                }
            }
            (best, steps, arg, found)
        })
        .collect();
    let b = res.iter().min_by_key(|x| x.0).map(|x| (x.0, x.2.clone())).into_iter().next().unwrap();
    let steps: u64 = res.iter().map(|x| x.1).sum();
    println!("{} n={n} skeleton={} seed={seed} secs={secs} steps={steps} best={} {}", a[1], a.get(5).map_or("-", |x| x), b.0, b.1);
    let all: HashSet<&String> = res.iter().flat_map(|x| &x.3).collect();
    for g in all {
        println!("FOUND {g}");
    }
}
