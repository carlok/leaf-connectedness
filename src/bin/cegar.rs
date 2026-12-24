//! Complete search for one skeleton shape, by SAT with lazily generated clauses.
//!
//!   cegar SHAPE OUTDIR [--exempt-xyw] [--seed S]     SHAPE = a,c1,c2,...
//!
//! Looks for a graph G on n = a+c1+c2+... vertices with P(3), without a Hamiltonian
//! 0-1 path, containing the skeleton: a path 0, 2, 3, ..., a-1, 1 and disjoint cycles
//! on the following blocks of vertices. One variable per vertex pair.
//! Clause families, each true of every such G (REPORT.md, "Search by skeleton"):
//!   S  skeleton edges, and the edge 01
//!   D  minimum degree 4
//!   H  not all edges of a given Hamiltonian 0-1 path
//!   C  not all edges of a given smaller cover. A cover is a spanning 0-1 path plus
//!      disjoint cycles; it is smaller if it has fewer cycles, or equally many and a
//!      shorter path. (The skeleton may be chosen as a smallest cover of G.)
//!   N  at least one non-edge of F, where F is a graph in which a given triple is not
//!      the leaf set of a spanning tree
//!   B  symmetry breaking, the only family that is not true of every labelled G:
//!      if path vertex p_i is the first with a neighbour on a cycle, then it is adjacent
//!      to the cycle's vertex 0 (rotate the cycle); and for the first cycle, no p_{a-1-i}
//!      is attached unless some p_0..p_i is (reverse the path)
//! Clauses go to OUTDIR/SHAPE.cls as "tag witness : literals". SAT ends in FOUND;
//! UNSAT in a clause set to be re-solved with a proof (checks/certify.py).
//! --par T grows T failing triples at a time on T threads. --exchange D sets how many
//! edges the covers added at the start may exchange (default 4).
//! --exempt-xyw drops the requirement for triples containing both 0 and 1: a relaxed
//! problem with known solutions, used as a positive control.
use leafconn::{
    dp::{self, Bits},
    graph::Graph,
    rng::Rng,
};
use rayon::prelude::*;
use std::collections::HashSet;
use std::io::Write;
use std::os::raw::{c_int, c_void};

unsafe extern "C" {
    fn ccadical_init() -> *mut c_void;
    fn ccadical_add(s: *mut c_void, lit: c_int);
    fn ccadical_set_option(s: *mut c_void, name: *const std::os::raw::c_char, v: c_int);
    fn ccadical_solve(s: *mut c_void) -> c_int;
    fn ccadical_val(s: *mut c_void, lit: c_int) -> c_int;
}

type Edge = (usize, usize);

fn var(u: usize, v: usize) -> i32 {
    let (u, v) = (u.min(v), u.max(v));
    (v * (v - 1) / 2 + u + 1) as i32
}

struct Solver {
    s: *mut c_void,
    seen: HashSet<Vec<i32>>,
    log: std::io::BufWriter<std::fs::File>,
    count: [usize; 6],
}

impl Solver {
    fn add(&mut self, tag: usize, witness: &str, mut c: Vec<i32>) -> bool {
        c.sort();
        if self.seen.contains(&c) {
            return false;
        }
        let lits: Vec<String> = c.iter().map(|l| l.to_string()).collect();
        writeln!(self.log, "{} {witness} : {}", ["S", "D", "H", "C", "N", "B"][tag], lits.join(" ")).unwrap();
        unsafe {
            for &l in &c {
                ccadical_add(self.s, l);
            }
            ccadical_add(self.s, 0);
        }
        self.seen.insert(c);
        self.count[tag] += 1;
        true
    }
}

const INF: u8 = 100;

/// cost[(m>>lo)*n+w] = fewest non-skeleton edges in a Hamiltonian lo-w path of G[m],
/// for m inside {lo, ..., n-1} minus `skip` (a bit mask) and containing lo.
fn cost_from(g: &Graph, sk: &Graph, lo: usize, skip: u32, cost: &mut Vec<u8>) {
    let n = g.n;
    cost.clear();
    cost.resize(n << (n - lo), INF);
    cost[n + lo] = 0;
    for k in (3..1u32 << (n - lo)).step_by(2) {
        let m = k << lo;
        if m & skip != 0 {
            continue;
        }
        for w in Bits(m & !(1 << lo)) {
            let p = (k ^ 1 << (w - lo)) as usize * n;
            let mut b = INF;
            for u in Bits(m & g.adj[w]) {
                b = b.min(cost[p + u] + (1 - sk.has(u, w) as u8));
            }
            cost[k as usize * n + w] = b.min(INF);
        }
    }
}

/// Cheapest Hamiltonian 0-1 path of G[m], m containing 0 and 1, from cost_from(0, skip={1}).
fn to_one(g: &Graph, sk: &Graph, cost: &[u8], m: u32) -> u8 {
    let p = (m & !2) as usize * g.n;
    Bits(m & g.adj[1]).map(|u| cost[p + u] + (1 - sk.has(u, 1) as u8)).min().unwrap_or(INF).min(INF)
}

/// A random cheapest lo-w path covering `m`, read back from `cost`.
fn extract(g: &Graph, sk: &Graph, cost: &[u8], lo: usize, mut m: u32, mut w: usize, r: &mut Rng) -> Vec<usize> {
    let n = g.n;
    let mut p = vec![w];
    while m.count_ones() > 1 {
        let c = cost[(m >> lo) as usize * n + w];
        let q = ((m ^ 1 << w) >> lo) as usize * n;
        let opts: Vec<usize> = Bits(m & g.adj[w]).filter(|&u| cost[q + u] + (1 - sk.has(u, w) as u8) == c).collect();
        m ^= 1 << w;
        w = opts[r.below(opts.len())];
        p.push(w);
    }
    p
}

/// A random cheapest 0-1 path covering `m`.
fn extract_to_one(g: &Graph, sk: &Graph, cost: &[u8], m: u32, r: &mut Rng) -> Vec<usize> {
    let best = to_one(g, sk, cost, m);
    let p = (m & !2) as usize * g.n;
    let opts: Vec<usize> = Bits(m & g.adj[1]).filter(|&u| cost[p + u] + (1 - sk.has(u, 1) as u8) == best).collect();
    let u = opts[r.below(opts.len())];
    let mut path = vec![1];
    path.extend(extract(g, sk, cost, 0, m & !2, u, r));
    path
}

/// Is {a,b,c} the leaf set of a spanning tree of g? Leaves never lie inside a path, so
/// it is enough to run over subsets of the other n-3 vertices. `tab[i][m]` is the set
/// of ends of paths that start at the i-th leaf and then cover exactly m.
struct Triple {
    order: Vec<usize>, // new label -> old label; the triple comes last
    h: Graph,
    tab: [Vec<u32>; 3],
}

impl Triple {
    fn new(g: &Graph, t: [usize; 3]) -> Self {
        let mut order: Vec<usize> = (0..g.n).filter(|v| !t.contains(v)).collect();
        order.extend(t);
        let mut h = Graph::empty(g.n);
        for i in 0..g.n {
            for j in 0..i {
                if g.has(order[i], order[j]) {
                    h.add(i, j);
                }
            }
        }
        Triple { order, h, tab: [vec![], vec![], vec![]] }
    }
    fn ok(&mut self) -> bool {
        let f = self.h.n - 3;
        let free = (1u32 << f) - 1;
        let adj = &self.h.adj;
        for (i, t) in self.tab.iter_mut().enumerate() {
            t.clear();
            t.resize(1 << f, 0);
            for m in 1..=free {
                let mut e = 0;
                if m & (m - 1) == 0 {
                    e = m & adj[f + i];
                } else {
                    for w in Bits(m) {
                        e |= ((t[(m ^ 1 << w) as usize] & adj[w] != 0) as u32) << w;
                    }
                }
                t[m as usize] = e;
            }
        }
        for i in 0..3 {
            let (j, k) = ((i + 1) % 3, (i + 2) % 3);
            // leg: leaf i, then exactly the vertices of m; path: leaf j, free - m, leaf k
            for m in 0..free {
                let rest = free & !m;
                if self.tab[j][rest as usize] & adj[f + k] == 0 {
                    continue;
                }
                let end = if m == 0 { adj[f + i] } else { self.h.nbhd(self.tab[i][m as usize]) };
                if end & rest != 0 {
                    return true;
                }
            }
        }
        false
    }
    /// Non-edges (old labels) of an edge-maximal supergraph in which the triple still
    /// fails, adding edges in random order.
    fn grow(&mut self, r: &mut Rng) -> Vec<Edge> {
        let mut non = vec![];
        for i in 0..self.h.n {
            for j in 0..i {
                if !self.h.has(i, j) {
                    non.push((i, j));
                }
            }
        }
        for i in (1..non.len()).rev() {
            non.swap(i, r.below(i + 1));
        }
        non.retain(|&(i, j)| {
            self.h.add(i, j);
            let ok = self.ok();
            if ok {
                self.h.del(i, j);
            }
            ok
        });
        non.iter().map(|&(i, j)| (self.order[i], self.order[j])).collect()
    }
}

fn show(l: &[usize]) -> String {
    l.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("-")
}

/// Clause and witness for a cover given as a 0-1 path followed by cycles.
fn cover_clause(sk: &Graph, parts: &[Vec<usize>]) -> (String, Vec<i32>) {
    let mut cl = vec![];
    for (i, p) in parts.iter().enumerate() {
        let mut es: Vec<Edge> = p.windows(2).map(|e| (e[0], e[1])).collect();
        if i > 0 {
            es.push((p[0], *p.last().unwrap()));
        }
        cl.extend(es.iter().filter(|e| !sk.has(e.0, e.1)).map(|e| -var(e.0, e.1)));
    }
    (parts.iter().map(|p| show(p)).collect::<Vec<_>>().join("+"), cl)
}

/// Every cover smaller than the skeleton that uses exactly `t` new edges.
struct Exchange<'a> {
    sk: &'a Graph,
    key: (usize, usize),
    out: Vec<Vec<Vec<usize>>>,
}

impl Exchange<'_> {
    /// `cur` is the open part (the path if `parts` is empty, else a cycle); `rest` are
    /// unused skeleton pieces; `whole` are the untouched skeleton cycles.
    fn go(&mut self, parts: &mut Vec<Vec<usize>>, cur: Vec<usize>, rest: &[Vec<usize>], whole: &[Vec<usize>]) {
        let end = *cur.last().unwrap();
        let on_path = parts.is_empty();
        let closed = if on_path { end == 1 } else { cur.len() >= 3 && !self.sk.has(cur[0], end) };
        if closed {
            parts.push(cur.clone());
            if rest.is_empty() {
                if (parts.len() - 1 + whole.len(), parts[0].len()) < self.key {
                    self.out.push(parts.iter().chain(whole).cloned().collect());
                }
            } else {
                // the next cycle starts with the first unused piece, to avoid repeats
                self.go(parts, rest[0].clone(), &rest[1..], whole);
            }
            parts.pop();
        }
        if on_path && end == 1 {
            return;
        }
        for i in 0..rest.len() {
            let mut r: Vec<Vec<usize>> = rest.to_vec();
            let p = r.remove(i);
            for flip in [false, true] {
                if flip && p.len() == 1 {
                    continue;
                }
                let q: Vec<usize> = if flip { p.iter().rev().copied().collect() } else { p.clone() };
                if self.sk.has(end, q[0]) || (q.contains(&1) && (!on_path || *q.last().unwrap() != 1)) {
                    continue;
                }
                let mut c = cur.clone();
                c.extend(q);
                self.go(parts, c, &r, whole);
            }
        }
    }
}

fn exchanges(sk: &Graph, path: &[usize], blocks: &[(usize, usize)], t: usize) -> Vec<Vec<Vec<usize>>> {
    // skeleton edges: (part, position); part 0 is the path
    let mut parts: Vec<Vec<usize>> = vec![path.to_vec()];
    parts.extend(blocks.iter().map(|&(s, c)| (s..s + c).collect::<Vec<_>>()));
    let mut edges = vec![];
    for (i, p) in parts.iter().enumerate() {
        for j in 0..p.len() - (i == 0) as usize {
            edges.push((i, j));
        }
    }
    let mut x = Exchange { sk, key: (blocks.len(), path.len()), out: vec![] };
    let mut pick: Vec<usize> = (0..t).collect();
    loop {
        // cut every part after the picked positions
        let (mut pieces, mut whole) = (vec![], vec![]);
        for (i, p) in parts.iter().enumerate() {
            let cuts: Vec<usize> = pick.iter().filter(|&&e| edges[e].0 == i).map(|&e| edges[e].1 + 1).collect();
            if i == 0 {
                let mut from = 0;
                for &c in cuts.iter().chain(std::iter::once(&p.len())) {
                    pieces.push(p[from..c].to_vec());
                    from = c;
                }
            } else if cuts.is_empty() {
                whole.push(p.clone());
            } else {
                for (j, &c) in cuts.iter().enumerate() {
                    let next = cuts[(j + 1) % cuts.len()];
                    let len = if cuts.len() == 1 { p.len() } else { (next + p.len() - c) % p.len() };
                    pieces.push((0..len).map(|k| p[(c + k) % p.len()]).collect());
                }
            }
        }
        x.go(&mut vec![], pieces[0].clone(), &pieces[1..], &whole);
        // next combination
        let mut i = t;
        while i > 0 && pick[i - 1] == edges.len() - t + i - 1 {
            i -= 1;
        }
        if i == 0 {
            return x.out;
        }
        pick[i - 1] += 1;
        for j in i..t {
            pick[j] = pick[j - 1] + 1;
        }
    }
}

/// All of `perms`, or a random selection of `k` of them (identity first).
fn images<'a>(perms: &'a [Vec<usize>], k: usize, r: &mut Rng) -> Vec<&'a Vec<usize>> {
    if perms.len() <= k {
        return perms.iter().collect();
    }
    std::iter::once(&perms[0]).chain((1..k).map(|_| &perms[r.below(perms.len())])).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let shape: Vec<usize> = args[1].split(',').map(|x| x.parse().unwrap()).collect();
    let dir = &args[2];
    let exempt = args.iter().any(|a| a == "--exempt-xyw");
    let seed = args.iter().position(|a| a == "--seed").map_or(1, |i| args[i + 1].parse().unwrap());
    let n: usize = shape.iter().sum();
    let a = shape[0];
    assert!(a >= 2 && shape[1..].iter().all(|&c| c >= 3));
    let path: Vec<usize> = std::iter::once(0).chain(2..a).chain(std::iter::once(1)).collect();
    let mut sk = Graph::empty(n);
    for w in path.windows(2) {
        sk.add(w[0], w[1]);
    }
    let mut blocks = vec![];
    let mut at = a;
    for &c in &shape[1..] {
        for j in 0..c {
            sk.add(at + j, at + (j + 1) % c);
        }
        blocks.push((at, c));
        at += c;
    }
    // Automorphisms of the skeleton fixing {0,1} as a set: path reversal, dihedral
    // group of each cycle. Every clause family is closed under them.
    let mut perms: Vec<Vec<usize>> = vec![(0..n).collect()];
    let mut rev: Vec<usize> = (0..n).collect();
    for i in 0..a {
        rev[path[i]] = path[a - 1 - i];
    }
    perms.push(rev);
    for &(s, c) in &blocks {
        let mut next = vec![];
        for p in &perms {
            for k in 0..c {
                for f in [false, true] {
                    let mut q = p.clone();
                    for j in 0..c {
                        q[s + j] = s + if f { (c + k - j) % c } else { (j + k) % c };
                    }
                    next.push(q);
                }
            }
        }
        perms = next;
    }
    sk.add(0, 1); // adding 01 creates no Hamiltonian 0-1 path and keeps P(3)
    let name = args[1].replace(',', "_");
    let file = std::fs::File::create(format!("{dir}/{name}.cls")).unwrap();
    let mut s = Solver { s: unsafe { ccadical_init() }, seen: HashSet::new(), log: std::io::BufWriter::new(file), count: [0; 6] };
    // solver options for experiments: --opt name=value
    for (i, _) in args.iter().enumerate().filter(|x| x.1 == "--opt") {
        let (k, v) = args[i + 1].split_once('=').unwrap();
        let k = std::ffi::CString::new(k).unwrap();
        unsafe { ccadical_set_option(s.s, k.as_ptr(), v.parse().unwrap()) };
    }
    for u in 0..n {
        for v in Bits(sk.adj[u]).filter(|&v| v > u) {
            s.add(0, &format!("{u}-{v}"), vec![var(u, v)]);
        }
    }
    for v in 0..n {
        let others: u32 = sk.full() & !(1 << v);
        // any n-4 of the n-1 possible neighbours contain a neighbour
        for m in 0..=sk.full() {
            if m & !others == 0 && m.count_ones() as usize == n - 4 {
                s.add(1, &v.to_string(), Bits(m).map(|u| var(u, v)).collect());
            }
        }
    }
    if !args.iter().any(|a| a == "--no-sym") {
        for (bi, &(st, c)) in blocks.iter().enumerate() {
            let to = |i: usize| (0..c).map(move |j| (i, st + j));
            for i in 0..a {
                let before: Vec<i32> = (0..i).flat_map(to).map(|(q, v)| var(path[q], v)).collect();
                for j in 0..c {
                    if j > 0 {
                        let mut cl = before.clone();
                        cl.extend([var(path[i], st), -var(path[i], st + j)]);
                        s.add(5, &format!("rot {bi}"), cl);
                    }
                    if bi == 0 && a - 1 - i > i {
                        let mut cl = before.clone();
                        cl.extend(to(i).map(|(q, v)| var(path[q], v)));
                        cl.push(-var(path[a - 1 - i], st + j));
                        s.add(5, "rev", cl);
                    }
                }
            }
        }
    }
    let par: usize = args.iter().position(|a| a == "--par").map_or(1, |i| args[i + 1].parse().unwrap());
    rayon::ThreadPoolBuilder::new().num_threads(par).build_global().unwrap();
    let depth = args.iter().position(|a| a == "--exchange").map_or(4, |i| args[i + 1].parse().unwrap());
    for t in 2..=depth {
        for parts in exchanges(&sk, &path, &blocks, t) {
            let (w, cl) = cover_clause(&sk, &parts);
            s.add(if parts.len() == 1 { 2 } else { 3 }, &w, cl);
        }
    }
    let mut r = Rng::new(seed);
    let (mut cost, mut ccost, mut ends) = (vec![], vec![], vec![]);
    const IMAGES: usize = 48; // images added per clause, a random subset if there are more
    let batch = 16;
    let start = std::time::Instant::now();
    let (mut iters, mut solve_time) = (0u64, 0.0);
    let result = loop {
        iters += 1;
        let t0 = std::time::Instant::now();
        let res = unsafe { ccadical_solve(s.s) };
        solve_time += t0.elapsed().as_secs_f64();
        if res == 20 {
            break "UNSAT".to_string();
        }
        let mut g = Graph::empty(n);
        for v in 1..n {
            for u in 0..v {
                if unsafe { ccadical_val(s.s, var(u, v)) } > 0 {
                    g.add(u, v);
                }
            }
        }
        if iters % 2000 == 0 {
            eprintln!("{name} iters={iters} clauses={:?} t={:.0}s", s.count, start.elapsed().as_secs_f64());
        }
        // 1. Hamiltonian 0-1 paths
        cost_from(&g, &sk, 0, 2, &mut cost);
        let full = g.full();
        ends.clear();
        ends.extend((0..=full >> 2).map(|m| to_one(&g, &sk, &cost, m << 2 | 3)));
        if to_one(&g, &sk, &cost, full) < INF {
            for _ in 0..batch {
                let p = extract_to_one(&g, &sk, &cost, full, &mut r);
                let short = p.windows(2).filter(|e| !sk.has(e[0], e[1])).count() <= 3;
                for q in images(&perms, if short { usize::MAX } else { IMAGES }, &mut r) {
                    let w: Vec<usize> = p.iter().map(|&v| q[v]).collect();
                    let c = w.windows(2).filter(|e| !sk.has(e[0], e[1])).map(|e| -var(e[0], e[1])).collect();
                    s.add(2, &show(&w), c);
                }
            }
            continue;
        }
        // 2. smaller covers that keep a proper subset U of the skeleton cycles and cover
        // the other vertices by a path, or by a path and one cycle
        let mut covers: Vec<(u8, Vec<Vec<usize>>)> = vec![];
        let cycle = |i: usize| (blocks[i].0..blocks[i].0 + blocks[i].1).collect::<Vec<_>>();
        let k = blocks.len();
        // (vertices of U, U, least length of the extra cycle)
        let kept: Vec<(u32, u32, usize)> = (0..(1u32 << k) - 1)
            .map(|u| {
                let um = Bits(u).flat_map(cycle).fold(0, |a, v| a | 1 << v);
                let least = if u.count_ones() as usize + 1 < k { 3 } else { blocks[(!u).trailing_zeros() as usize].1 + 1 };
                (um, u, least)
            })
            .collect();
        for &(um, u, _) in &kept[1..] {
            let c = to_one(&g, &sk, &cost, full & !um);
            if c < INF {
                for _ in 0..4 {
                    let mut parts = vec![extract_to_one(&g, &sk, &cost, full & !um, &mut r)];
                    parts.extend(Bits(u).map(cycle));
                    covers.push((c, parts));
                }
            }
        }
        for lo in 2..=n - 3 {
            // cycles whose lowest vertex is lo; keep the few cheapest
            let mut cand: Vec<(u8, u32, usize, usize)> = vec![];
            let mut ready = false;
            for j in (7..1u32 << (n - lo)).step_by(2) {
                let m = j << lo;
                let len = m.count_ones() as usize;
                for (i, &(um, _, least)) in kept.iter().enumerate() {
                    if len < least || m & um != 0 {
                        continue;
                    }
                    let pc = ends[((full & !m & !um) >> 2) as usize];
                    if pc >= INF {
                        continue;
                    }
                    if !ready {
                        cost_from(&g, &sk, lo, 0, &mut ccost);
                        ready = true;
                    }
                    for w in Bits(g.adj[lo] & m) {
                        let cc = ccost[j as usize * n + w];
                        let total = pc + cc + (1 - sk.has(lo, w) as u8);
                        if cc < INF && (cand.len() < 8 || total < cand[7].0) {
                            cand.push((total, m, w, i));
                            cand.sort();
                            cand.truncate(8);
                        }
                    }
                }
            }
            for (t, m, w, i) in cand {
                let (um, u, _) = kept[i];
                let mut parts = vec![extract_to_one(&g, &sk, &cost, full & !m & !um, &mut r)];
                parts.push(extract(&g, &sk, &ccost, lo, m, w, &mut r));
                parts.extend(Bits(u).map(cycle));
                covers.push((t, parts));
            }
        }
        if !covers.is_empty() {
            covers.sort();
            covers.truncate(40);
            for (cost, parts) in covers {
                for q in images(&perms, if cost <= 3 { usize::MAX } else { IMAGES }, &mut r) {
                    let img: Vec<Vec<usize>> = parts.iter().map(|p| p.iter().map(|&v| q[v]).collect()).collect();
                    let (w, cl) = cover_clause(&sk, &img);
                    s.add(3, &w, cl);
                }
            }
            continue;
        }
        // 3. triples that are not leaf sets
        // 3a. vertex cuts: a tree whose leaves include three vertices of S leaves at most
        // |S|-1 components when S is removed, and one component if |S| = 3
        let mut cuts: Vec<(usize, u32, Vec<u32>)> = vec![];
        for sm in 0..=full {
            let size = sm.count_ones() as usize;
            if !(3..=n / 2).contains(&size) || (exempt && sm & 3 == 3) {
                continue;
            }
            let groups = if size == 3 { 2 } else { size };
            let mut m = full & !sm;
            let mut comps = vec![];
            while m != 0 {
                let mut c = m & m.wrapping_neg();
                loop {
                    let next = c | g.nbhd(c) & m;
                    if next == c {
                        break;
                    }
                    c = next;
                }
                m &= !c;
                comps.push(c);
            }
            if comps.len() >= groups {
                comps.sort_by_key(|c| c.count_ones());
                let rest = comps.split_off(groups - 1).into_iter().fold(0, |x, y| x | y);
                comps.push(rest);
                let sq: u32 = comps.iter().map(|c| c.count_ones().pow(2)).sum();
                let non = ((n - size) * (n - size) - sq as usize) / 2;
                cuts.push((non, sm, comps));
            }
        }
        if !cuts.is_empty() {
            cuts.sort();
            cuts.truncate(12);
            for (_, sm, comps) in cuts {
                let mut keep: Vec<Edge> = vec![];
                for i in 0..comps.len() {
                    for j in 0..i {
                        keep.extend(Bits(comps[i]).flat_map(|u| Bits(comps[j]).map(move |v| (u, v))));
                    }
                }
                let w: Vec<usize> = Bits(sm).take(3).collect();
                for q in images(&perms, IMAGES, &mut r) {
                    let c = keep.iter().map(|e| var(q[e.0], q[e.1])).collect();
                    s.add(4, &show(&[q[w[0]], q[w[1]], q[w[2]]]), c);
                }
            }
            continue;
        }
        // 3b. sample triples; fall back to the full check if few of them fail
        let mut all: Vec<[usize; 3]> = vec![];
        for x in 0..n {
            for y in x + 1..n {
                all.extend((y + 1..n).filter(|_| !(exempt && x == 0 && y == 1)).map(|z| [x, y, z]));
            }
        }
        for i in (1..all.len()).rev() {
            all.swap(i, r.below(i + 1));
        }
        let want = par.max(3);
        let mut bad: Vec<[usize; 3]> = vec![];
        for chunk in all[..60.min(all.len())].chunks(12) {
            bad.par_extend(chunk.par_iter().filter(|t| !Triple::new(&g, **t).ok()));
            if bad.len() >= want {
                break;
            }
        }
        if bad.is_empty() {
            bad = dp::bad_triples(&g).iter().filter(|t| !(exempt && t.0 == 0 && t.1 == 1)).map(|t| [t.0, t.1, t.2]).collect();
            if bad.is_empty() {
                break format!("FOUND {}", g.to_g6());
            }
            for i in (1..bad.len()).rev() {
                bad.swap(i, r.below(i + 1));
            }
        }
        bad.truncate(want);
        let jobs: Vec<([usize; 3], u64)> = bad.into_iter().map(|t| (t, r.next())).collect();
        let grown: Vec<([usize; 3], Vec<Edge>)> =
            jobs.into_par_iter().map(|(t, seed)| (t, Triple::new(&g, t).grow(&mut Rng::new(seed)))).collect();
        for (t, keep) in grown {
            for q in images(&perms, IMAGES, &mut r) {
                let c = keep.iter().map(|e| var(q[e.0], q[e.1])).collect();
                s.add(4, &show(&[q[t[0]], q[t[1]], q[t[2]]]), c);
            }
        }
    };
    s.log.flush().unwrap();
    println!("shape={} n={n} iters={iters} clauses S/D/H/C/N/B={:?} solver={solve_time:.1}s time={:.1}s exempt={exempt} {result}", args[1], s.count, start.elapsed().as_secs_f64());
}
