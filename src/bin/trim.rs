//! Shorten a CaDiCaL LRAT proof and cut it into segments.
//! usage: trim CLAUSES LRAT LEMMAS SEGMENTS SIZE
//!
//! CLAUSES is the number of input clauses (ids 1..=CLAUSES). LEMMAS gets, in order, the
//! lemmas the empty clause depends on. SEGMENTS gets one line per SIZE lemmas: the ids of the
//! input clauses and of the earlier lemmas (numbered from 0 in LEMMAS) that the segment uses.
//! Nothing here is trusted: dratify checks every segment from those clauses.
//! The proof stays on disk, so it may be larger than memory.
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::os::unix::fs::FileExt;

const BLOCK: u64 = 1 << 26;
const NONE: u32 = u32::MAX;

/// The hints of a line "id lits 0 hints 0".
fn hints(line: &str) -> impl Iterator<Item = usize> + '_ {
    let rest = line.split_ascii_whitespace().skip(1).skip_while(|&x| x != "0").skip(1);
    // a negative hint would be a RAT step; run CaDiCaL with --factor=0
    rest.take_while(|&x| x != "0").map(|h| h.parse().expect("RAT step"))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let m: usize = args[1].parse().unwrap();
    let file = File::open(&args[2]).unwrap();
    let reader = || BufReader::with_capacity(1 << 20, File::open(&args[2]).unwrap());

    // Pass 1: where each lemma starts, and the lemma index of each id.
    let mut start: Vec<u64> = vec![];
    let mut index: Vec<u32> = vec![]; // by id - m - 1
    let (mut at, mut line, mut r) = (0u64, String::new(), reader());
    let k = loop {
        line.clear();
        let len = r.read_line(&mut line).unwrap() as u64;
        assert!(len > 0 && line.ends_with('\n'), "no empty clause");
        let mut it = line.split_ascii_whitespace();
        let id: usize = it.next().unwrap().parse().unwrap();
        let first = it.next().unwrap();
        if first != "d" {
            index.resize(id - m, NONE);
            index[id - m - 1] = start.len() as u32;
            start.push(at);
        }
        at += len;
        if first == "0" {
            break start.len();
        }
    };
    start.push(at);
    let lemma = |h: usize| {
        let i = index[h - m - 1];
        assert!(i != NONE, "unknown hint");
        i as usize
    };

    // Pass 2, backwards: which lemmas are needed.
    let mut keep = vec![false; k];
    keep[k - 1] = true;
    let mut hi = k;
    let mut buf = vec![];
    while hi > 0 {
        let mut lo = hi - 1;
        while lo > 0 && start[hi] - start[lo - 1] <= BLOCK {
            lo -= 1;
        }
        buf.resize((start[hi] - start[lo]) as usize, 0);
        file.read_exact_at(&mut buf, start[lo]).unwrap();
        for i in (lo..hi).rev() {
            if keep[i] {
                let text = &buf[(start[i] - start[lo]) as usize..(start[i + 1] - start[lo]) as usize];
                // deletion lines may follow; the lemma is the first line
                let end = text.iter().position(|&b| b == b'\n').unwrap();
                for h in hints(std::str::from_utf8(&text[..end]).unwrap()).filter(|&h| h > m) {
                    keep[lemma(h)] = true;
                }
            }
        }
        hi = lo;
    }
    let mut number = vec![NONE; k];
    let mut kept = 0;
    for i in (0..k).filter(|&i| keep[i]) {
        number[i] = kept;
        kept += 1;
    }

    // Pass 3: write the needed lemmas and what each segment uses.
    let mut out = BufWriter::with_capacity(1 << 20, File::create(&args[3]).unwrap());
    let mut seg = BufWriter::with_capacity(1 << 20, File::create(&args[4]).unwrap());
    let size: u32 = args[5].parse().unwrap();
    let mut used: Vec<usize> = vec![];
    let mut r = reader();
    let mut i = 0;
    while i < k {
        line.clear();
        r.read_line(&mut line).unwrap();
        if line.split_ascii_whitespace().nth(1) == Some("d") {
            continue;
        }
        if keep[i] {
            for l in line.split_ascii_whitespace().skip(1).take_while(|&x| x != "0") {
                write!(out, "{l} ").unwrap();
            }
            writeln!(out, "0").unwrap();
            used.extend(hints(&line));
            let j = number[i];
            if (j + 1) % size == 0 || i + 1 == k {
                let first = j / size * size;
                used.sort_unstable();
                used.dedup();
                for h in used.iter().filter(|&&h| h <= m) {
                    write!(seg, "{h} ").unwrap();
                }
                write!(seg, "|").unwrap();
                for j in used.iter().filter(|&&h| h > m).map(|&h| number[lemma(h)]).filter(|&j| j < first) {
                    write!(seg, " {j}").unwrap();
                }
                writeln!(seg).unwrap();
                used.clear();
            }
        }
        i += 1;
    }
}
