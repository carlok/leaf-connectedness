//! 3-leaf-connected graphs that are not Hamilton-connected.
//! Checker A: dynamic programming over vertex subsets.
pub mod dp;
pub mod graph;
pub mod rng;

#[cfg(test)]
mod tests {
    use crate::{dp, dp::Work, graph::Graph};

    #[test]
    fn paper_graph() {
        let g6 = include_str!("../data/paper.g6").lines().collect::<Vec<_>>();
        let h = Graph::from_g6(g6[0]).unwrap();
        assert_eq!((h.n, h.edges()), (18, 24));
        assert_eq!(h.join_k2().to_g6(), g6[1]);
        let mut w = Work::default();
        assert!(w.good_factor(&h));
        // the matching obstruction of PROOFS.md, Theorem 3.1
        assert!(!w.traceable(&h) && !dp::path_cycle_cover(&h, w.any_table()));
    }

    #[test]
    fn small_cases() {
        let c5 = Graph::from_edges(5, &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]);
        assert_eq!(dp::bad_pairs(&c5).len(), 5);
        let k5 = Graph::from_g6("D~{").unwrap();
        assert!(dp::p2(&k5) && dp::p3(&k5));
        let star = Graph::from_edges(4, &[(0, 1), (0, 2), (0, 3)]);
        assert_eq!(dp::bad_triples(&star), vec![(0, 1, 2), (0, 1, 3), (0, 2, 3)]);
    }
}
