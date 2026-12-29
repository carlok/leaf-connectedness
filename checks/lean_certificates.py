"""Write the certificates that Lean's kernel checks: lean/LeafConnectedness/Certificates/OrderNN.lean.

For every shape of an order, cegar finds the clauses and CaDiCaL writes an LRAT proof. The proof is cut down to the
clauses and lemmas it uses and written in the format of lean/LeafConnectedness/Checker.lean. Nothing here is trusted:
Lean re-derives every clause from its description and checks every lemma.

usage: lean_certificates.py [--out DIR] [--rounds R] ORDER ...

Needs target/release/cegar and cadical. The files in the repository were written with --rounds 600, in three minutes on
two cores; fewer rounds give longer proofs. Orders up to 12 work. From order 13 on, some clauses are not explained by a
vertex cut, and the script stops.
"""
from __future__ import annotations

import argparse
import itertools
import random
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CEGAR = ROOT / "target/release/cegar"
CERTIFICATES = ROOT / "lean/LeafConnectedness/Certificates"


def partitions(least, total):
    """Nondecreasing lists of numbers >= least with this sum, in the order of `partitions` in Shapes.lean."""
    if total == 0:
        yield []
    for d in range(least, total + 1):
        for rest in partitions(d, total - d):
            yield [d, *rest]


def shapes(n):
    return [(a, cs) for a in range(2, n - 2) for cs in partitions(3, n - a)]


def edge(u, v):
    """The number of an edge, as `eidx` in Checker.lean."""
    u, v = min(u, v), max(u, v)
    return v * (v - 1) // 2 + u


def prove(clauses, file, seed):
    """The clauses and lemmas of an LRAT proof that lead to the empty clause: (used clauses, [(lemma, hints)]).
    Clauses are given by their positions in the list, lemmas by the numbers that follow."""
    order = list(range(len(clauses)))
    if seed:
        random.Random(seed).shuffle(order)
    with open(f"{file}.cnf", "w") as f:
        f.write(f"p cnf {max(abs(x) for c in clauses for x in c[2])} {len(clauses)}\n")
        f.writelines(" ".join(map(str, clauses[i][2])) + " 0\n" for i in order)
    cmd = ["cadical", "--no-binary", "--lrat", "--factor=0", f"--seed={seed}", f"{file}.cnf", f"{file}.lrat"]
    if subprocess.run(cmd, capture_output=True).returncode != 20:  # 20: unsatisfiable
        raise ValueError(f"no proof for {file}")
    proof, last = {}, None
    with open(f"{file}.lrat") as f:
        for line in f:
            i, *t = line.split()
            if t[0] == "d":
                continue
            z = t.index("0")
            proof[int(i)] = [int(x) for x in t[:z]], [int(x) for x in t[z + 1 : -1]]
            if z == 0:
                last = int(i)
                break
    need = {last}
    for i in sorted(proof, reverse=True):
        if i in need:
            need.update(proof[i][1])
    used = [i for i in sorted(need) if i <= len(clauses)]
    at = {i: k for k, i in enumerate([*used, *(i for i in sorted(need) if i > len(clauses))])}
    return [clauses[order[i - 1]] for i in used], [
        (proof[i][0], [at[h] for h in proof[i][1]]) for i in sorted(need) if i > len(clauses)
    ]


def size(clauses, lemmas):
    """About the number of characters of a certificate."""
    return 25 * len(clauses) + sum(56 + 4 * len(h) for _, h in lemmas)


def search(a, cs, d, rounds):
    """Clauses that contradict each other, from a run of cegar, and a proof. Short proofs are found by proving the same
    again from the clauses of the shortest proof so far, in another order."""
    shape = ",".join(map(str, [a, *cs]))
    out = subprocess.run([CEGAR, shape, d], capture_output=True, text=True, check=True).stdout
    if not out.strip().endswith("UNSAT"):
        raise ValueError(f"{shape}: {out}")
    file = Path(d) / shape.replace(",", "_")
    clauses = []
    for line in Path(f"{file}.cls").read_text().splitlines():
        head, lits = line.split(" : ")
        clauses.append((*head.split(" ", 1), [int(x) for x in lits.split()]))
    best = prove(clauses, file, 0)
    for seed in range(1, rounds + 1):
        new = prove(best[0], file, seed)
        if size(*new) < size(*best):
            best = new
    return best


def cut(n, clause):
    """A clause N as a vertex cut: the vertices that are adjacent to all others in the graph F of all pairs that are
    not in the clause, and the components of the rest of F."""
    nb = [{w for w in range(n) if w != v and edge(v, w) not in clause} for v in range(n)]
    s = [v for v in range(n) if len(nb[v]) == n - 1]
    left, parts = set(range(n)) - set(s), []
    while left:
        part, stack = [], [left.pop()]
        while stack:
            v = stack.pop()
            part.append(v)
            new = nb[v] & left
            left -= new
            stack.extend(new)
        parts.append(sorted(part))
    between = {edge(u, v) for g, h in itertools.combinations(parts, 2) for u in g for v in h}
    if between != clause or len(parts) < (2 if len(s) == 3 else max(len(s), 4)):
        raise ValueError(f"clause {sorted(clause)} is not explained by a vertex cut")
    return s, parts


def lists(ls):
    return [len(ls), *itertools.chain(*([len(l) + 1, *(v + 1 for v in l)] for l in ls))]


def describe(n, a, cs, tag, witness, pos, neg):
    """A clause as digits for `Fast.read` in Checker.lean. Vertices are numbered along the path, then the cycles."""
    label = {0: 0, 1: a - 1, **{v: v - 1 for v in range(2, a)}, **{v: v for v in range(a, n)}}
    if tag == "D":
        v = label[int(witness)]
        return [2, v + 1, *(w + 1 for w in range(n) if w != v and edge(v, w) not in pos)]
    if tag == "B":
        ((p, c),) = [(p, c) for p in range(a) for c in range(a, n) if edge(p, c) in neg]
        starts = [a + sum(cs[:i]) for i in range(len(cs))]
        i = max(i for i, s in enumerate(starts) if s <= c)
        block = range(starts[i], starts[i] + cs[i])
        if pos == {edge(q, w) for q in range(p) for w in block} | {edge(p, starts[i])}:
            return [2, i + 1, p + 1, c - starts[i] + 1]
        return [2, a - p, c - a + 1]
    if tag in ("H", "C"):
        path, *cycles = ([label[int(x)] for x in p.split("-")] for p in witness.split("+"))
        return [0, *lists([path[1:-1] if path[0] == 0 else path[-2:0:-1], *cycles])]
    return [1, *lists([(c := cut(n, pos))[0], *c[1]])]


def number(digits, base):
    x = 0
    for d in reversed(digits):
        assert 0 <= d < base
        x = base * x + d
    return x


def certificate(a, cs, d, rounds):
    n = a + sum(cs)
    clauses, proof = search(a, cs, d, rounds)
    label = {0: 0, 1: a - 1, **{v: v - 1 for v in range(2, a)}, **{v: v for v in range(a, n)}}
    new = [None, *(edge(label[u], label[v]) for v in range(1, n) for u in range(v))]
    core, lemmas, at = [], [], {}
    for i, (tag, witness, lits) in enumerate(clauses):
        if tag != "S":  # these edges are known to be present
            pos, neg = {new[x] for x in lits if x > 0}, {new[-x] for x in lits if x < 0}
            at[i] = len(at)
            core.append(number(describe(n, a, cs, tag, witness, pos, neg), 16))
    for i, (lits, hints) in enumerate(proof, len(clauses)):
        at[i] = len(at)
        hints = [at[h] + 1 for h in hints if h in at]
        clause = sum(1 << (new[x] if x > 0 else 96 + new[-x]) for x in lits)
        lemmas.append(clause + (len(hints) + (number(hints, 2**16) << 16) << 192))
    return max(len(at) // 64, 1).bit_length() - 1, core, lemmas


def wrap(numbers):
    lines = ["  ["]
    for i, x in enumerate(numbers):
        t = f"{x:#x}," if i + 1 < len(numbers) else f"{x:#x}]"
        if len(lines[-1]) + len(t) > 118:
            lines.append("  ")
        lines[-1] += t if lines[-1].isspace() or lines[-1].endswith("[") else " " + t
    return "\n".join(lines)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--out", type=Path, default=CERTIFICATES)
    p.add_argument("--rounds", type=int, default=100)
    p.add_argument("orders", type=int, nargs="+")
    args = p.parse_args()
    if not shutil.which("cadical"):
        raise SystemExit("cadical not found")
    args.out.mkdir(exist_ok=True)
    for n in args.orders:
        text = f"""module

public import LeafConnectedness.Shapes

/-! Certificates for the shapes of order {n}. Written by `checks/lean_certificates.py`. -/

public section

namespace LeafConnectedness

set_option maxRecDepth 100000
"""
        names, count = [], [0, 0]
        for a, cs in shapes(n):
            with tempfile.TemporaryDirectory() as d:
                depth, core, lemmas = certificate(a, cs, d, args.rounds)
            names.append("_".join(map(str, ["excluded", a, *cs])))
            count = [count[0] + len(core), count[1] + len(lemmas)]
            text += f"\ntheorem {names[-1]} : Excluded {a} {cs} := ⟨{depth},\n{wrap(core)},\n{wrap(lemmas)},\n  by decide +kernel⟩\n"
        table = ", ".join(f"({a}, {cs})" for a, cs in shapes(n))
        text += f"""
theorem excluded_order_{n} : ∀ s ∈ shapes {n}, Excluded s.1 s.2 := by
  have h : shapes {n} = [{table}] := by
    decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨{", ".join(names)}⟩

end LeafConnectedness
"""
        (args.out / f"Order{n:02}.lean").write_text(text)
        print(f"order {n}: {len(names)} shapes, {count[0]} clauses, {count[1]} lemmas", flush=True)


if __name__ == "__main__":
    main()
