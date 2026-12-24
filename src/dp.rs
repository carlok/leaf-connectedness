//! Checker A. Hamiltonian paths of every induced subgraph by subset DP, and
//! spanning trees with three prescribed leaves read off as "path + leg".
//!
//! A tree with exactly three leaves a, b, c is a spider: a b-c path P plus a leg
//! from a whose far end hangs on an internal vertex of P. So {a,b,c} is a leaf
//! set iff V splits into A (containing a) and B (containing b, c) such that A has
//! a Hamiltonian path a..a', B has a Hamiltonian path b..c, and a' has a
//! neighbour in B other than b and c.
use crate::graph::Graph;

pub struct Bits(pub u32);
impl Iterator for Bits {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let i = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(i)
    }
}

/// t[m] = set of w such that G[m] has a Hamiltonian path starting at `s` and ending at w.
pub fn from_source(g: &Graph, s: usize, t: &mut Vec<u32>) {
    let size = 1usize << g.n;
    t.clear();
    t.resize(size, 0);
    t[1 << s] = 1 << s;
    for m in 0..size as u32 {
        if m >> s & 1 == 0 || m == 1 << s {
            continue;
        }
        let mut r = 0;
        for w in Bits(m & !(1 << s)) {
            if t[(m ^ 1 << w) as usize] & g.adj[w] != 0 {
                r |= 1 << w;
            }
        }
        t[m as usize] = r;
    }
}

/// t[m] = set of end vertices of Hamiltonian paths of G[m].
pub fn any_source(g: &Graph, t: &mut Vec<u32>) {
    let size = 1usize << g.n;
    t.clear();
    t.resize(size, 0);
    for m in 1..size as u32 {
        if m & (m - 1) == 0 {
            t[m as usize] = m;
            continue;
        }
        let mut r = 0;
        for w in Bits(m) {
            if t[(m ^ 1 << w) as usize] & g.adj[w] != 0 {
                r |= 1 << w;
            }
        }
        t[m as usize] = r;
    }
}

pub fn traceable(g: &Graph) -> bool {
    let mut t = vec![];
    any_source(g, &mut t);
    t[g.full() as usize] != 0
}

/// Pairs (u,v), u<v, with no Hamiltonian u-v path.
pub fn bad_pairs(g: &Graph) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut t = vec![];
    for u in 0..g.n {
        from_source(g, u, &mut t);
        for v in u + 1..g.n {
            if t[g.full() as usize] >> v & 1 == 0 {
                out.push((u, v));
            }
        }
    }
    out
}

pub fn p2(g: &Graph) -> bool {
    g.n >= 3 && bad_pairs(g).is_empty()
}

/// Triples that are not the leaf set of any spanning tree.
pub fn bad_triples(g: &Graph) -> Vec<(usize, usize, usize)> {
    let n = g.n;
    let tabs: Vec<Vec<u32>> = (0..n)
        .map(|s| {
            let mut t = vec![];
            from_source(g, s, &mut t);
            t
        })
        .collect();
    // ok[b][c] (b<c) = set of a such that {a,b,c} is a leaf set with a on the leg
    let mut ok = vec![[0u32; 32]; n];
    for am in 1..g.full() {
        let bm = g.full() & !am;
        if bm.count_ones() < 3 {
            continue;
        }
        // attach[a] = vertices of B adjacent to a possible far end of the leg from a
        let mut leg = [0u32; 32];
        let mut any = false;
        for a in Bits(am) {
            leg[a] = g.nbhd(tabs[a][am as usize]) & bm;
            any |= leg[a] != 0;
        }
        if !any {
            continue;
        }
        for b in Bits(bm) {
            for c in Bits(tabs[b][bm as usize] & !((2u32 << b) - 1)) {
                for a in Bits(am) {
                    if leg[a] & !(1 << b | 1 << c) != 0 {
                        ok[b][c] |= 1 << a;
                    }
                }
            }
        }
    }
    let mut bad = vec![];
    for a in 0..n {
        for b in a + 1..n {
            for c in b + 1..n {
                if ok[a][b] >> c & 1 == 0 && ok[a][c] >> b & 1 == 0 && ok[b][c] >> a & 1 == 0 {
                    bad.push((a, b, c));
                }
            }
        }
    }
    bad
}

pub fn p3(g: &Graph) -> bool {
    g.n >= 4 && bad_triples(g).is_empty()
}

/// Buffers for repeated analysis of join factors H.
#[derive(Default)]
pub struct Work {
    any: Vec<u32>,
    src: Vec<u32>,
}

impl Work {
    /// Is H traceable? Leaves the table in place for `leafable`.
    pub fn traceable(&mut self, h: &Graph) -> bool {
        any_source(h, &mut self.any);
        self.any[h.full() as usize] != 0
    }
    /// Is there a Hamiltonian s-e path?
    pub fn ham_path(&mut self, g: &Graph, s: usize, e: usize) -> bool {
        from_source(g, s, &mut self.src);
        self.src[g.full() as usize] >> e & 1 == 1
    }
    /// Is v a leaf of a spanning tree with at most 3 leaves? Requires a prior
    /// call of `traceable` on the same H. The tree splits into the path from v up
    /// to (not including) the branch vertex, and the rest, which is a path.
    pub fn leafable(&mut self, h: &Graph, v: usize) -> bool {
        from_source(h, v, &mut self.src);
        let full = h.full();
        if self.src[full as usize] != 0 {
            return true;
        }
        for m in 1..full {
            let e = self.src[m as usize];
            if e != 0 && self.any[(full & !m) as usize] != 0 && h.nbhd(e) & full & !m != 0 {
                return true;
            }
        }
        false
    }
    /// Vertices that are not a leaf of any spanning tree with at most 3 leaves.
    pub fn unleafable(&mut self, h: &Graph) -> u32 {
        self.traceable(h);
        (0..h.n).filter(|&v| !self.leafable(h, v)).fold(0, |a, v| a | 1 << v)
    }
    /// The condition of Prop. A.2 (k=2): lambda(H)=3 and every vertex is a leaf
    /// of some 3-leaf spanning tree.
    pub fn good_factor(&mut self, h: &Graph) -> bool {
        h.n >= 4 && !self.traceable(h) && (0..h.n).all(|v| self.leafable(h, v))
    }
}

/// Pairs whose addition to a nontraceable H creates a Hamiltonian path: u ends a
/// Hamiltonian path of some A and v one of V\A. Row u is a bit mask of such v.
pub fn completing_pairs(h: &Graph, any: &[u32]) -> [u32; 32] {
    let mut r = [0u32; 32];
    let full = h.full();
    for m in (1..full).step_by(2) {
        let (a, b) = (any[m as usize], any[(full & !m) as usize]);
        if a != 0 && b != 0 {
            for u in Bits(a) {
                r[u] |= b;
            }
            for v in Bits(b) {
                r[v] |= a;
            }
        }
    }
    r
}

/// Pairs whose addition to G creates a Hamiltonian x-y path (G has none).
pub fn completing_pairs_xy(g: &Graph, tx: &[u32], ty: &[u32]) -> [u32; 32] {
    let mut r = [0u32; 32];
    let full = g.full();
    for m in 1..full {
        let (a, b) = (tx[m as usize], ty[(full & !m) as usize]);
        if a != 0 && b != 0 {
            for u in Bits(a) {
                r[u] |= b;
            }
            for v in Bits(b) {
                r[v] |= a;
            }
        }
    }
    r
}

impl Work {
    pub fn any_table(&self) -> &[u32] {
        &self.any
    }
}

/// Does H have a spanning subgraph consisting of one path and any number (>= 0)
/// of disjoint cycles? This fails iff the maximum simple 2-matching of H has
/// fewer than n-1 edges. `any` is the table of `any_source`.
pub fn path_cycle_cover(h: &Graph, any: &[u32]) -> bool {
    let size = 1usize << h.n;
    // cyc[m]: G[m] is Hamiltonian. Paths from the lowest vertex of m.
    let mut cyc = vec![false; size];
    let mut t = vec![0u32; size];
    for s in 0..h.n {
        t[1 << s] = 1 << s;
        for m in ((1u32 << s)..size as u32).step_by(1 << (s + 1)).map(|m| m | 1 << s) {
            if m.count_ones() == 1 {
                continue;
            }
            let mut r = 0;
            for w in Bits(m & !(1 << s)) {
                if t[(m ^ 1 << w) as usize] & h.adj[w] != 0 {
                    r |= 1 << w;
                }
            }
            t[m as usize] = r;
            if m.count_ones() >= 3 && r & h.adj[s] != 0 {
                cyc[m as usize] = true;
            }
        }
    }
    // cover[m]: m splits into disjoint cycles
    let mut cover = vec![false; size];
    cover[0] = true;
    for m in 1..size as u32 {
        let low = m & m.wrapping_neg();
        let rest = m ^ low;
        let mut s = rest;
        loop {
            if cyc[(s | low) as usize] && cover[(rest & !s) as usize] {
                cover[m as usize] = true;
                break;
            }
            if s == 0 {
                break;
            }
            s = (s - 1) & rest;
        }
    }
    (0..size).any(|m| any[m] != 0 && cover[size - 1 - m])
}
