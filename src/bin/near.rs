//! Filter: print nontraceable 2-connected H whose number of unleafable vertices is <= K.
use leafconn::{dp, dp::Work, graph::Graph};
fn main() {
    let k: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut w = Work::default();
    for l in std::io::stdin().lines() {
        let l = l.unwrap();
        let g = Graph::from_g6(&l).unwrap();
        let d: Vec<u32> = (0..g.n).map(|v| g.adj[v].count_ones()).collect();
        let max = (0..g.n).all(|u| (u + 1..g.n).all(|v| g.has(u, v) || d[u] + d[v] <= g.n as u32 - 2));
        if max && !w.traceable(&g) {
            let u = w.unleafable(&g);
            if u.count_ones() <= k {
                println!("{l} m={} nb={} deg={d:?} bad={:?}", g.edges(), dp::path_cycle_cover(&g, w.any_table()), dp::Bits(u).collect::<Vec<_>>());
            }
        }
    }
}
