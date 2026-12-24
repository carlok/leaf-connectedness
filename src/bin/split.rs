//! Pick the variable to split a CNF on. usage: split CNF
//!
//! Propagates the unit clauses, then prints the free variable with the largest weighted
//! number of occurrences (2^-length per clause). Only a heuristic: nothing here is trusted.
fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut lines = text.lines();
    let nv: usize = lines.next().unwrap().split_whitespace().nth(2).unwrap().parse().unwrap();
    let mut clauses: Vec<Vec<i32>> =
        lines.map(|l| l.split_ascii_whitespace().map(|x| x.parse().unwrap()).filter(|&x| x != 0).collect()).collect();
    let mut val = vec![0i32; nv + 1];
    let value = |val: &[i32], l: i32| val[l.unsigned_abs() as usize] * l.signum();
    loop {
        let mut new = false;
        clauses.retain_mut(|c| {
            if c.iter().any(|&l| value(&val, l) > 0) {
                return false;
            }
            c.retain(|&l| value(&val, l) == 0);
            if c.len() == 1 {
                val[c[0].unsigned_abs() as usize] = c[0].signum();
                new = true;
            }
            c.len() > 1
        });
        if !new {
            break;
        }
    }
    let mut w = vec![0f64; nv + 1];
    for c in &clauses {
        for l in c {
            w[l.unsigned_abs() as usize] += 0.5f64.powi(c.len() as i32);
        }
    }
    let best = (1..=nv).filter(|&v| val[v] == 0).max_by(|&a, &b| w[a].total_cmp(&w[b])).unwrap();
    println!("{best}");
}
