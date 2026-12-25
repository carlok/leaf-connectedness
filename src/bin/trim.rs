//! Shorten a CaDiCaL LRAT proof and cut it into segments.
//! usage: trim CLAUSES LRAT LEMMAS SEGMENTS SIZE
//!
//! CLAUSES is the number of input clauses (ids 1..=CLAUSES). LEMMAS gets, in order, the
//! lemmas the empty clause depends on. SEGMENTS gets one line per SIZE lemmas: the ids of the
//! input clauses and of the earlier lemmas (numbered from 0 in LEMMAS) that the segment uses.
//! Nothing here is trusted: dratify checks every segment from those clauses.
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
    let mut keep = vec![false; k];
    keep[k - 1] = true;
    for i in (0..k).rev() {
        if keep[i] {
            for &h in hints[ends[i].1..ends[i + 1].1].iter().filter(|&&h| h as usize >= m) {
                keep[h as usize - m] = true;
            }
        }
    }
    let kept: Vec<usize> = (0..k).filter(|&i| keep[i]).collect();
    let mut number = vec![0u32; k];
    for (j, &i) in kept.iter().enumerate() {
        number[i] = j as u32;
    }
    let mut out = BufWriter::new(std::fs::File::create(&args[3]).unwrap());
    for &i in &kept {
        for l in &lits[ends[i].0..ends[i + 1].0] {
            write!(out, "{l} ").unwrap();
        }
        writeln!(out, "0").unwrap();
    }
    let mut out = BufWriter::new(std::fs::File::create(&args[4]).unwrap());
    let size: usize = args[5].parse().unwrap();
    for (s, seg) in kept.chunks(size).enumerate() {
        let start = (s * size) as u32;
        let mut used: Vec<u32> = seg.iter().flat_map(|&i| &hints[ends[i].1..ends[i + 1].1]).copied().collect();
        used.sort_unstable();
        used.dedup();
        for &h in used.iter().filter(|&&h| (h as usize) < m) {
            write!(out, "{} ", h + 1).unwrap();
        }
        write!(out, "|").unwrap();
        for j in used.iter().filter(|&&h| h as usize >= m).map(|&h| number[h as usize - m]).filter(|&j| j < start) {
            write!(out, " {j}").unwrap();
        }
        writeln!(out).unwrap();
    }
}
