"""Independent verification of one cegar run (OUTDIR/SHAPE.cls), without the Rust code.

1. Every clause is re-derived from its witness:
   S  is a skeleton edge or 01;  D  says "v has a neighbour in this (n-4)-set";
   H  is the set of edges of a Hamiltonian 0-1 path;  C  of a smaller cover;
   B  is one of the symmetry-breaking clauses, regenerated here;
   N  the graph F of all pairs not in the clause has no spanning tree whose leaf set
      is the witness triple. Shown by a vertex cut if the triple lies in a set S whose
      removal leaves too many components, else by an exhaustive search written
      separately from the Rust one.
2. CaDiCaL solves the clause set again and writes a DRAT proof.
3. dratify checks the proof.
usage: certify.py OUTDIR SHAPE [SHAPE ...]
"""
from __future__ import annotations

import itertools
import subprocess
import sys
import tempfile
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path


def setup(shape):
    a, *cs = map(int, shape.split(","))
    n = a + sum(cs)
    path = [0, *range(2, a), 1]
    cycles, at = [], a
    for c in cs:
        cycles.append(list(range(at, at + c)))
        at += c
    sk = {frozenset(e) for e in zip(path, path[1:])} | {frozenset((0, 1))}
    for c in cycles:
        sk |= {frozenset((c[i], c[i - 1])) for i in range(len(c))}
    return n, path, cycles, sk


def symmetry_clauses(path, cycles, var):
    out = set()
    a = len(path)
    for k, cyc in enumerate(cycles):
        for i, p in enumerate(path):
            before = [var(q, c) for q in path[:i] for c in cyc]
            for c in cyc[1:]:
                out.add(frozenset(before + [var(p, cyc[0]), -var(p, c)]))
            if k == 0 and i < a - 1 - i:
                for c in cyc:
                    out.add(frozenset(before + [var(p, d) for d in cyc] + [-var(path[a - 1 - i], c)]))
    return out


def cut_reason(n, nb, triple):
    """Try S = common neighbourhood type cuts: the triple lies in some S with too many
    components of F - S. F is edge-maximal, so S = vertices adjacent to everything."""
    s = {v for v in range(n) if len(nb[v]) == n - 1}
    if not set(triple) <= s:
        return False
    left, comps = set(range(n)) - s, 0
    while left:
        stack = [left.pop()]
        while stack:
            new = nb[stack.pop()] & left
            left -= new
            stack.extend(new)
        comps += 1
    return comps > (1 if len(s) == 3 else len(s) - 1)


def no_tree(n, nb, triple):
    """Exhaustive: no spanning tree of F has leaf set `triple`. Memoised search over
    (vertices still free, end of the current walk). A tree is a b-c path P and a leg
    from a to an inner vertex of P: walk the leg first, then P, and require that the
    end of the leg sees an inner vertex of P."""
    mask = [sum(1 << w for w in nb[v]) for v in range(n)]

    for a, b, c in ((triple[0], triple[1], triple[2]), (triple[1], triple[0], triple[2]), (triple[2], triple[0], triple[1])):
        @lru_cache(maxsize=None)
        def path_to_c(h, free):
            """Hamiltonian path from h through exactly `free` and then to c."""
            if not free:
                return bool(mask[h] >> c & 1)
            m = mask[h] & free
            while m:
                w = m & -m
                if path_to_c(w.bit_length() - 1, free ^ w):
                    return True
                m ^= w
            return False

        seen = set()
        inner = (1 << n) - 1 - (1 << a) - (1 << b) - (1 << c)
        stack = [(a, inner)]
        while stack:
            h, free = stack.pop()
            if (h, free) in seen:
                continue
            seen.add((h, free))
            if free and mask[h] & free and path_to_c(b, free):
                return False
            m = mask[h] & free
            while m:
                w = m & -m
                stack.append((w.bit_length() - 1, free ^ w))
                m ^= w
    return True


def check_clauses(shape, file):
    n, path, cycles, sk = setup(shape)
    pairs = [(u, v) for v in range(1, n) for u in range(v)]
    index = {frozenset(p): i + 1 for i, p in enumerate(pairs)}

    def var(u, v):
        return index[frozenset((u, v))]

    sym = symmetry_clauses(path, cycles, var)
    key = (len(cycles), len(path))
    count, clauses, todo = Counter(), [], {}
    for line in open(file):
        head, lits = line.split(" : ")
        tag, wit = head.split(" ", 1)
        lits = [int(x) for x in lits.split()]
        clause = frozenset(lits)
        if tag == "S":
            ok = len(lits) == 1 and frozenset(pairs[lits[0] - 1]) in sk
        elif tag == "D":
            v = int(wit)
            ok = len(clause) == n - 4 and all(x > 0 and v in pairs[x - 1] for x in lits)
        elif tag in "HC":
            parts = [[int(x) for x in p.split("-")] for p in wit.split("+")]
            p, cyc = parts[0], parts[1:]
            edges = [frozenset(e) for e in zip(p, p[1:])]
            for c in cyc:
                edges += [frozenset((c[i], c[i - 1])) for i in range(len(c))]
            ok = (p[0], p[-1]) in ((0, 1), (1, 0)) and sorted(sum(parts, [])) == list(range(n))
            ok &= all(len(c) >= 3 for c in cyc) and (len(cyc), len(p)) < key and (tag == "C") == bool(cyc)
            ok &= clause == {-index[e] for e in edges if e not in sk}
        elif tag == "B":
            ok = clause in sym
        elif tag == "N":
            ok = all(x > 0 for x in lits)
            todo[clause] = tuple(int(x) for x in wit.split("-"))
        else:
            ok = False
        if not ok:
            raise AssertionError(f"{shape}: bad clause {line}")
        count[tag] += 1
        clauses.append(lits)
    # Images of one graph under the skeleton's symmetries are isomorphic; check one per
    # class of an explicit canonical image, so nothing is skipped by a hash.
    group = automorphisms(n, path, cycles)
    done, cuts, searched = set(), 0, 0
    for clause, triple in todo.items():
        if (clause, frozenset(triple)) in done:
            continue
        non = {frozenset(pairs[x - 1]) for x in clause}
        nb = [{w for w in range(n) if w != v and frozenset((v, w)) not in non} for v in range(n)]
        if len(set(triple)) != 3:
            raise AssertionError(f"{shape}: bad triple")
        if cut_reason(n, nb, triple):
            cuts += 1
        elif no_tree(n, nb, triple):
            searched += 1
        else:
            raise AssertionError(f"{shape}: triple {triple} is a leaf set; clause {sorted(clause)}")
        for g in group:
            done.add((frozenset(index[frozenset(g[v] for v in pairs[x - 1])] for x in clause), frozenset(g[v] for v in triple)))
    return clauses, len(pairs), count, cuts, searched


def automorphisms(n, path, cycles):
    group = [list(range(n))]
    rev = list(range(n))
    for u, v in zip(path, reversed(path)):
        rev[u] = v
    group.append(rev)
    for c in cycles:
        new = []
        for g in group:
            for k, sign in itertools.product(range(len(c)), (1, -1)):
                h = list(g)
                for i, v in enumerate(c):
                    h[v] = c[(k + sign * i) % len(c)]
                new.append(h)
        group = new
        if len(group) > 2000:
            break  # a subgroup is enough: it only saves work
    return group


def certify(outdir, shape):
    import cdclkit_native  # noqa: F401  (registers the compiled DRAT checker)
    import cdclkit  # noqa: F401
    from dratify import check_proof, parse_dimacs_file

    t0 = time.time()
    file = Path(outdir) / f"{shape.replace(',', '_')}.cls"
    clauses, nv, count, cuts, searched = check_clauses(shape, file)
    t1 = time.time()
    with tempfile.TemporaryDirectory(dir=outdir) as tmp:
        cnf, drat = Path(tmp) / "f.cnf", Path(tmp) / "f.drat"
        with open(cnf, "w") as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)
        r = subprocess.run(["cadical", "-q", "--no-binary", str(cnf), str(drat)], capture_output=True, text=True)
        if r.returncode != 20:
            raise AssertionError(f"{shape}: cadical returned {r.returncode}")
        t2 = time.time()
        res = check_proof(parse_dimacs_file(str(cnf)), drat.read_text())
        size = drat.stat().st_size
    if not (res.ok and res.reached_empty):
        raise AssertionError(f"{shape}: proof rejected: {res}")
    tags = " ".join(f"{t}={count[t]}" for t in "SDHCNB")
    return (f"shape={shape} n={sum(map(int, shape.split(',')))} {tags} N_cut={cuts} N_search={searched} proof_bytes={size} "
            f"clauses_s={t1 - t0:.1f} solve_s={t2 - t1:.1f} drat_s={time.time() - t2:.1f} VERIFIED")


if __name__ == "__main__":
    for s in sys.argv[2:]:
        print(certify(sys.argv[1], s), flush=True)
