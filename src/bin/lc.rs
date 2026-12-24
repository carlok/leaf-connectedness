//! Checker A on the command line. Reads graph6 from stdin.
//!   lc g    order, edges, P2, P3, number of bad pairs and bad triples
//!   lc h    order, edges, traceable, number of unleafable vertices, Prop. A.2 condition
//!   lc join print the graph6 of the join with K_2
use leafconn::{dp, graph::Graph};
use rayon::prelude::*;
use std::io::{BufRead, Write};

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let lines: Vec<String> = std::io::stdin().lock().lines().map(|l| l.unwrap()).collect();
    let out: Vec<String> = lines
        .par_iter()
        .with_max_len(64)
        .map(|l| {
            let g = Graph::from_g6(l).unwrap_or_else(|| panic!("bad graph6: {l}"));
            match mode.as_str() {
                "g" => {
                    let (p, t) = (dp::bad_pairs(&g).len(), dp::bad_triples(&g).len());
                    let (p2, p3) = (g.n >= 3 && p == 0, g.n >= 4 && t == 0);
                    format!("{l} {} {} {} {} {p} {t}", g.n, g.edges(), p2 as u8, p3 as u8)
                }
                "h" => {
                    let mut w = dp::Work::default();
                    let u = w.unleafable(&g).count_ones();
                    let tr = w.traceable(&g);
                    let good = w.good_factor(&g);
                    format!("{l} {} {} {} {u} {}", g.n, g.edges(), tr as u8, good as u8)
                }
                "join" => g.join_k2().to_g6(),
                _ => panic!("usage: lc g|h|join < graphs.g6"),
            }
        })
        .collect();
    let mut o = std::io::BufWriter::new(std::io::stdout().lock());
    for l in out {
        writeln!(o, "{l}").unwrap();
    }
}
