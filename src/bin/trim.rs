//! Shorten a CaDiCaL LRAT proof. usage: trim CLAUSES LRAT CORE DRAT
//!
//! CLAUSES is the number of input clauses (ids 1..=CLAUSES). Keeps only the lemmas the
//! empty clause depends on. CORE gets the ids of the input clauses used, DRAT the kept
//! lemmas, with every clause deleted right after its last use. Nothing here is trusted:
//! dratify checks DRAT against the CORE clauses.
use std::collections::HashMap;
use std::io::{BufRead, BufWriter, Write};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let m: usize = args[1].parse().unwrap();
    let mut ids: HashMap<u64, u32> = HashMap::new(); // lemma id -> index
    let (mut lits, mut hints): (Vec<i16>, Vec<u32>) = (vec![], vec![]);
    let mut ends: Vec<(usize, usize)> = vec![(0, 0)];
    let mut file = std::io::BufReader::with_capacity(1 << 20, std::fs::File::open(&args[2]).unwrap());
    let mut line = String::new();
    let mut empty = false;
    while !empty {
        line.clear();
        assert!(file.read_line(&mut line).unwrap() > 0, "no empty clause");
        let mut it = line.split_ascii_whitespace();
        let id: u64 = it.next().unwrap().parse().unwrap();
        let mut it = it.peekable();
        if it.peek() == Some(&"d") {
            continue;
        }
        let start = lits.len();
        lits.extend(it.by_ref().take_while(|&x| x != "0").map(|x| x.parse::<i16>().unwrap()));
        empty = lits.len() == start;
        for h in it.take_while(|&x| x != "0") {
            // a negative hint would be a RAT step; run CaDiCaL with --factor=0
            let h: u64 = h.parse().expect("RAT step");
            hints.push(if h <= m as u64 { h as u32 - 1 } else { m as u32 + ids[&h] });
        }
        ids.insert(id, ends.len() as u32 - 1);
        ends.push((lits.len(), hints.len()));
    }
    let k = ends.len() - 1;
    // last[c] = 1 + index of the last kept lemma that uses clause c, 0 if unused
    let mut last = vec![0u32; m + k];
    last[m + k - 1] = k as u32;
    for i in (0..k).rev() {
        if last[m + i] > 0 {
            for &h in &hints[ends[i].1..ends[i + 1].1] {
                last[h as usize] = last[h as usize].max(i as u32 + 1);
            }
        }
    }
    let mut core = BufWriter::new(std::fs::File::create(&args[3]).unwrap());
    let mut used = 0;
    for c in (0..m).filter(|&c| last[c] > 0) {
        writeln!(core, "{}", c + 1).unwrap();
        used += 1;
    }
    let mut out = BufWriter::new(std::fs::File::create(&args[4]).unwrap());
    let mut kept = 0;
    for i in (0..k).filter(|&i| last[m + i] > 0) {
        for l in &lits[ends[i].0..ends[i + 1].0] {
            write!(out, "{l} ").unwrap();
        }
        writeln!(out, "0").unwrap();
        kept += 1;
        let mut done: Vec<u32> = hints[ends[i].1..ends[i + 1].1].iter().copied().filter(|&h| last[h as usize] == i as u32 + 1).collect();
        done.sort_unstable();
        done.dedup();
        for h in done.into_iter().filter(|&h| h as usize >= m) {
            let j = h as usize - m;
            if ends[j + 1].0 - ends[j].0 > 1 {
                write!(out, "d ").unwrap();
                for l in &lits[ends[j].0..ends[j + 1].0] {
                    write!(out, "{l} ").unwrap();
                }
                writeln!(out, "0").unwrap();
            }
        }
    }
    println!("core {used}/{m} lemmas {kept}/{k}");
}
