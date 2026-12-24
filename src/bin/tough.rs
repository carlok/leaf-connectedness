//! Classifies nontraceable H (graph6 on stdin): does some nonempty S have
//! c(H-S) >= |S|+2? Prints those that pass the component test, with nb=true if H has
//! a spanning path plus disjoint cycles, and a summary.
use leafconn::{dp, dp::Work, graph::Graph};
fn main() {
    let (mut hard, mut pass) = (0, 0);
    let mut w = Work::default();
    for l in std::io::stdin().lines() {
        let l = l.unwrap();
        let g = Graph::from_g6(&l).unwrap();
        if w.traceable(&g) {
            continue;
        }
        hard += 1;
        if (1..g.full()).all(|s| g.components(g.full() & !s) <= s.count_ones() + 1) {
            pass += 1;
            let u = w.unleafable(&g);
            println!("{l} m={} nb={} unleafable={u:b}", g.edges(), dp::path_cycle_cover(&g, w.any_table()));
        }
    }
    println!("SUM hard={hard} pass={pass}");
}
