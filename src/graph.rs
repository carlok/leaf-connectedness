//! Graphs on at most 32 vertices as adjacency bit masks, and graph6 I/O.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Graph {
    pub n: usize,
    pub adj: [u32; 32],
}

impl Graph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= 32);
        Graph { n, adj: [0; 32] }
    }
    pub fn from_edges(n: usize, edges: &[(usize, usize)]) -> Self {
        let mut g = Self::empty(n);
        for &(u, v) in edges {
            g.add(u, v);
        }
        g
    }
    #[inline]
    pub fn full(&self) -> u32 {
        if self.n == 32 { !0 } else { (1u32 << self.n) - 1 }
    }
    #[inline]
    pub fn has(&self, u: usize, v: usize) -> bool {
        self.adj[u] >> v & 1 == 1
    }
    #[inline]
    pub fn add(&mut self, u: usize, v: usize) {
        assert!(u != v);
        self.adj[u] |= 1 << v;
        self.adj[v] |= 1 << u;
    }
    #[inline]
    pub fn del(&mut self, u: usize, v: usize) {
        self.adj[u] &= !(1 << v);
        self.adj[v] &= !(1 << u);
    }
    pub fn edges(&self) -> usize {
        self.adj[..self.n].iter().map(|a| a.count_ones() as usize).sum::<usize>() / 2
    }
    pub fn min_degree(&self) -> u32 {
        self.adj[..self.n].iter().map(|a| a.count_ones()).min().unwrap_or(0)
    }
    /// Union of the neighbourhoods of the vertices in `s`.
    #[inline]
    pub fn nbhd(&self, mut s: u32) -> u32 {
        let mut r = 0;
        while s != 0 {
            r |= self.adj[s.trailing_zeros() as usize];
            s &= s - 1;
        }
        r
    }
    /// Number of components of the subgraph induced by `m`.
    pub fn components(&self, mut m: u32) -> u32 {
        let mut c = 0;
        while m != 0 {
            let mut comp = m & m.wrapping_neg();
            loop {
                let next = comp | (self.nbhd(comp) & m);
                if next == comp {
                    break;
                }
                comp = next;
            }
            m &= !comp;
            c += 1;
        }
        c
    }
    /// Join with K_2: two new adjacent vertices, adjacent to everything.
    pub fn join_k2(&self) -> Self {
        let mut g = *self;
        g.n += 2;
        let (x, y) = (self.n, self.n + 1);
        for v in 0..self.n {
            g.add(v, x);
            g.add(v, y);
        }
        g.add(x, y);
        g
    }

    pub fn from_g6(s: &str) -> Option<Self> {
        let b = s.trim().as_bytes();
        let n = (*b.first()?).checked_sub(63)? as usize;
        if n > 32 || b.len() != 1 + (n * n.saturating_sub(1) / 2).div_ceil(6) {
            return None;
        }
        let mut g = Self::empty(n);
        let mut i = 0;
        for v in 1..n {
            for u in 0..v {
                if (b[1 + i / 6].checked_sub(63)? >> (5 - i % 6)) & 1 == 1 {
                    g.add(u, v);
                }
                i += 1;
            }
        }
        Some(g)
    }
    pub fn to_g6(&self) -> String {
        let mut out = vec![self.n as u8 + 63];
        let (mut acc, mut k) = (0u8, 0);
        for v in 1..self.n {
            for u in 0..v {
                acc = acc << 1 | self.has(u, v) as u8;
                k += 1;
                if k == 6 {
                    out.push(acc + 63);
                    (acc, k) = (0, 0);
                }
            }
        }
        if k > 0 {
            out.push((acc << (6 - k)) + 63);
        }
        String::from_utf8(out).unwrap()
    }
}
