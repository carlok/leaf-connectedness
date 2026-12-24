//! Exhaustive scan of a graph6 stream (one thread; run several with geng res/mod).
//!   geng -C n | scan h        every H: count, nontraceable, by number of unleafable vertices
//!   geng -C n | scan hmax     same, but only H with d(u)+d(v) <= n-2 on nonadjacent pairs
//!   geng -c -d4 n | scan g    G with d(u)+d(v) <= n on nonadjacent pairs, not P(2); P(3)?
//! The degree filters lose nothing: see REPORT.md, "Facts used". One summary line, plus
//! one FOUND line per example.
use leafconn::{dp, graph::Graph};
use std::io::BufRead;

fn degree_filter(g: &Graph, bound: u32) -> bool {
    let d: Vec<u32> = (0..g.n).map(|v| g.adj[v].count_ones()).collect();
    (0..g.n).all(|u| (u + 1..g.n).all(|v| g.has(u, v) || d[u] + d[v] <= bound))
}

fn main() {
    let mode = std::env::args().nth(1).expect("mode");
    let (mut total, mut passed, mut hard, mut found) = (0u64, 0u64, 0u64, 0u64);
    let mut hist = [0u64; 33];
    let mut w = dp::Work::default();
    let mut input = std::io::BufReader::with_capacity(1 << 20, std::io::stdin().lock());
    let mut line = String::new();
    let mut n = 0;
    while input.read_line(&mut line).unwrap() > 0 {
        let g = Graph::from_g6(&line).unwrap_or_else(|| panic!("bad graph6 {line}"));
        n = g.n;
        total += 1;
        let ok = match mode.as_str() {
            "h" => true,
            "hmax" => degree_filter(&g, n as u32 - 2),
            "g" => degree_filter(&g, n as u32),
            _ => panic!("mode"),
        };
        if ok {
            passed += 1;
            if mode == "g" {
                if !dp::bad_pairs(&g).is_empty() {
                    hard += 1;
                    if dp::p3(&g) {
                        found += 1;
                        println!("FOUND {}", line.trim());
                    }
                }
            } else if !w.traceable(&g) {
                hard += 1;
                let k = w.unleafable(&g).count_ones();
                hist[k as usize] += 1;
                if k == 0 {
                    found += 1;
                    println!("FOUND {}", line.trim());
                }
            }
        }
        line.clear();
    }
    let h: Vec<String> = hist.iter().enumerate().filter(|x| *x.1 > 0).map(|(i, c)| format!("{i}:{c}")).collect();
    println!("SUM mode={mode} n={n} total={total} passed={passed} hard={hard} found={found} unleafable={}", h.join(","));
}
