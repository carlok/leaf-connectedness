"""Independent verification of one cegar run (OUTDIR/SHAPE.cls).

1. CaDiCaL solves the clause set again and writes an LRAT proof. If it needs more than LIMIT
   conflicts, the problem is split on a variable and both halves are treated the same way.
2. trim (Rust) keeps only the lemmas and input clauses that a proof uses. It is not trusted:
3. dratify checks every trimmed proof, from the used input clauses and the assumed literals.
4. The assumptions of the pieces are checked to cover every assignment.
5. Every input clause used in some piece is re-derived from its witness, without the Rust code:
   S  is a skeleton edge or 01;  D  says "v has a neighbour in this (n-4)-set";
   H  is the set of edges of a Hamiltonian 0-1 path;  C  of a smaller cover;
   B  is one of the symmetry-breaking clauses, regenerated here;
   N  the graph F of all pairs not in the clause has no spanning tree whose leaf set
      is the witness triple. Shown by a vertex cut if the triple lies in a set S whose
      removal leaves too many components, else by an exhaustive search written
      separately from the Rust one.
usage: certify.py [--jobs J] [--limit L] OUTDIR SHAPE [SHAPE ...]
"""
from __future__ import annotations

import argparse
import itertools
import subprocess
import tempfile
import time
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

BIN = Path(__file__).resolve().parent.parent / "target/release"
LIMIT = 100_000  # conflicts before a piece is split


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


@lru_cache(maxsize=1)
def read(file):
    with open(file) as f:
        return f.read().splitlines()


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


def check_lines(shape, file, ids):
    """Check the clauses on these lines, except that N clauses are only returned."""
    n, path, cycles, sk = setup(shape)
    pairs = [(u, v) for v in range(1, n) for u in range(v)]
    index = {frozenset(p): i + 1 for i, p in enumerate(pairs)}

    def var(u, v):
        return index[frozenset((u, v))]

    sym = symmetry_clauses(path, cycles, var)
    key = (len(cycles), len(path))
    lines = read(file)
    count, todo = Counter(), []
    for i in ids:
        line = lines[i]
        head, lits = line.split(" : ")
        tag, wit = head.split(" ", 1)
        lits = [int(x) for x in lits.split()]
        clause = frozenset(lits)
        if tag == "S":
            ok = len(lits) == 1 and lits[0] > 0 and frozenset(pairs[lits[0] - 1]) in sk
        elif tag == "D":
            v = int(wit)
            ok = len(clause) == n - 4 and all(x > 0 and v in pairs[x - 1] for x in lits)
        elif tag in ("H", "C"):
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
            triple = tuple(int(x) for x in wit.split("-"))
            ok = all(x > 0 for x in lits) and len(set(triple)) == 3 and set(triple) <= set(range(n))
            todo.append((clause, triple))
        else:
            ok = False
        if not ok:
            raise AssertionError(f"{shape}: bad clause {line}")
        count[tag] += 1
    return count, todo


def check_triples(n, todo):
    """Check N clauses; returns how many were settled by a cut."""
    pairs = [(u, v) for v in range(1, n) for u in range(v)]
    cuts = 0
    for clause, triple in todo:
        non = {frozenset(pairs[x - 1]) for x in clause}
        nb = [{w for w in range(n) if w != v and frozenset((v, w)) not in non} for v in range(n)]
        if cut_reason(n, nb, triple):
            cuts += 1
        elif not no_tree(n, nb, triple):
            raise AssertionError(f"triple {triple} is a leaf set; clause {sorted(clause)}")
    return cuts


def spread(pool, fn, args, items, size):
    """fn(*args, chunk) over chunks of items, in the pool if there is one."""
    chunks = [items[i : i + size] for i in range(0, len(items), size)]
    if pool is None:
        return [fn(*args, c) for c in chunks]
    return [f.result() for f in [pool.submit(fn, *args, c) for c in chunks]]


def check_clauses(shape, file, ids=None, pool=None):
    n, path, cycles, _ = setup(shape)
    pairs = [(u, v) for v in range(1, n) for u in range(v)]
    index = {frozenset(p): i + 1 for i, p in enumerate(pairs)}
    ids = list(range(len(read(file)))) if ids is None else ids
    count, todo = Counter(), {}
    for c, t in spread(pool, check_lines, (shape, file), ids, 20_000):
        count += c
        todo.update(t)
    # Images of one graph under the skeleton's symmetries are isomorphic; check one per
    # class of an explicit canonical image, so nothing is skipped by a hash.
    group = automorphisms(n, path, cycles)
    done, reps = set(), []
    for clause, triple in todo.items():
        if (clause, frozenset(triple)) in done:
            continue
        reps.append((clause, triple))
        for g in group:
            done.add((frozenset(index[frozenset(g[v] for v in pairs[x - 1])] for x in clause), frozenset(g[v] for v in triple)))
    cuts = sum(spread(pool, check_triples, (n,), reps, 50))
    return count, cuts, len(reps) - cuts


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


def piece(shape, file, outdir, cube, limit):
    """Refute the clauses together with the literals of `cube`. Returns the variable to split
    on if that takes too long, else the lines used, the lemmas and bytes of the checked proof."""
    import cdclkit_native  # noqa: F401  (registers the compiled DRAT checker)
    import cdclkit  # noqa: F401
    from dratify import check_proof, parse_dimacs_file

    n = sum(map(int, shape.split(",")))
    clauses = [line.split(" : ")[1] for line in read(file)]
    m = len(clauses)
    clauses += map(str, cube)

    def write(path, cs):
        path.write_text(f"p cnf {n * (n - 1) // 2} {len(cs)}\n" + "".join(c + " 0\n" for c in cs))

    with tempfile.TemporaryDirectory(dir=outdir, suffix=".noindex") as tmp:
        cnf, lrat, core, drat = (Path(tmp) / x for x in ("f.cnf", "f.lrat", "core", "f.drat"))
        write(cnf, clauses)
        cmd = ["cadical", "-q", "--no-binary", "--lrat", "--factor=0", "-c", str(limit), str(cnf), str(lrat)]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode == 0:
            return int(subprocess.run([BIN / "split", cnf], capture_output=True, text=True, check=True).stdout), None
        if r.returncode != 20:
            raise AssertionError(f"{shape} {cube}: cadical returned {r.returncode}")
        subprocess.run([BIN / "trim", str(len(clauses)), lrat, core, drat], capture_output=True, check=True)
        lrat.unlink()
        used = [int(x) - 1 for x in core.read_text().split()]
        write(cnf, [clauses[i] for i in used])
        proof = drat.read_text()
        res = check_proof(parse_dimacs_file(str(cnf)), proof)
    if not (res.ok and res.reached_empty):
        raise AssertionError(f"{shape} {cube}: proof rejected: {res}")
    return None, ([i for i in used if i < m], len(proof))


def covers(cubes):
    """Every assignment satisfies exactly one cube: they exclude each other pairwise, and
    their shares 2^-length add up to 1."""
    sets = [frozenset(c) for c in cubes]
    apart = all(any(-x in b for x in a) for a, b in itertools.combinations(sets, 2))
    clean = all(len({abs(x) for x in c}) == len(c) for c in cubes)
    return apart and clean and sum(Fraction(1, 2 ** len(c)) for c in cubes) == 1


def certify(outdir, shape, pool=None, limit=LIMIT):
    t0 = time.time()
    file = str(Path(outdir) / f"{shape.replace(',', '_')}.cls")
    todo, leaves, used, size = [()], [], set(), 0

    def record(cube, var, leaf):
        nonlocal size
        if leaf is None:
            todo.extend([(*cube, var), (*cube, -var)])
        else:
            leaves.append(cube)
            used.update(leaf[0])
            size += leaf[1]

    if pool is None:
        while todo:
            cube = todo.pop()
            record(cube, *piece(shape, file, outdir, cube, limit))
    else:
        running = {}
        while todo or running:
            while todo:
                cube = todo.pop()
                running[pool.submit(piece, shape, file, outdir, cube, limit)] = cube
            for f in wait(running, return_when=FIRST_COMPLETED).done:
                record(running.pop(f), *f.result())
    if not covers(leaves):
        raise AssertionError(f"{shape}: the pieces do not cover everything")
    t1 = time.time()
    count, cuts, searched = check_clauses(shape, file, sorted(used), pool)
    tags = " ".join(f"{t}={count[t]}" for t in "SDHCNB")
    return (f"shape={shape} n={sum(map(int, shape.split(',')))} {tags} N_cut={cuts} N_search={searched} pieces={len(leaves)} "
            f"proof_bytes={size} proofs_s={t1 - t0:.1f} clauses_s={time.time() - t1:.1f} VERIFIED")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--limit", type=int, default=LIMIT, help="conflicts before a piece is split")
    ap.add_argument("outdir")
    ap.add_argument("shapes", nargs="+")
    a = ap.parse_args()
    pool = ProcessPoolExecutor(a.jobs) if a.jobs > 1 else None
    for s in a.shapes:
        print(certify(a.outdir, s, pool, a.limit), flush=True)
