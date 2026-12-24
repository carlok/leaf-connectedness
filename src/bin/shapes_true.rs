//! Ground truth for the positive control of `cegar --exempt-xyw`, by enumeration.
//! geng -c -d4 n | shapes_true  prints every skeleton shape that is a smallest cover of
//! some (G, x, y) with xy an edge, no Hamiltonian x-y path, and every triple not
//! containing both x and y a leaf set.
use leafconn::{
    dp,
    graph::Graph,
};
use std::collections::BTreeSet;

fn partitions(m: u32, cyc: &[bool], cur: &mut Vec<u32>, out: &mut BTreeSet<Vec<u32>>) {
    if m == 0 {
        let mut v = cur.clone();
        v.sort();
        out.insert(v);
        return;
    }
    let low = m & m.wrapping_neg();
    let rest = m ^ low;
    let mut s = rest;
    while s != 0 {
        if cyc[(s | low) as usize] {
            cur.push(s.count_ones() + 1);
            partitions(rest & !s, cyc, cur, out);
            cur.pop();
        }
        s = (s - 1) & rest;
    }
}

fn main() {
    let mut shapes: BTreeSet<(usize, u32, Vec<u32>)> = BTreeSet::new();
    let (mut total, mut hits) = (0u64, 0u64);
    for l in std::io::stdin().lines() {
        let g = Graph::from_g6(&l.unwrap()).unwrap();
        total += 1;
        let pairs: Vec<_> = dp::bad_pairs(&g).into_iter().filter(|p| g.has(p.0, p.1)).collect();
        if pairs.is_empty() {
            continue;
        }
        let bad = dp::bad_triples(&g);
        for (x, y) in pairs {
            if !bad.iter().all(|t| [t.0, t.1, t.2].contains(&x) && [t.0, t.1, t.2].contains(&y)) {
                continue;
            }
            hits += 1;
            let full = g.full();
            let mut cyc = vec![false; 1 << g.n];
            let mut t = vec![];
            for s in 0..g.n {
                dp::from_source(&g, s, &mut t);
                for m in 0..=full {
                    if m.count_ones() >= 3 && m.trailing_zeros() as usize == s && t[m as usize] & g.adj[s] != 0 {
                        cyc[m as usize] = true;
                    }
                }
            }
            dp::from_source(&g, x, &mut t);
            let mut best: BTreeSet<(usize, u32, Vec<u32>)> = BTreeSet::new();
            for m in 0..=full {
                if t[m as usize] >> y & 1 == 1 {
                    let mut out = BTreeSet::new();
                    partitions(full & !m, &cyc, &mut vec![], &mut out);
                    best.extend(out.into_iter().map(|c| (c.len(), m.count_ones(), c)));
                }
            }
            if let Some((k, a, _)) = best.first().cloned() {
                shapes.extend(best.into_iter().filter(|s| s.0 == k && s.1 == a));
            }
        }
    }
    for (_, a, c) in &shapes {
        println!("{a},{}", c.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
    }
    eprintln!("graphs={total} (G,x,y) with the relaxed property={hits}");
}
