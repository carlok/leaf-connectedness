"""Write lean/LeafConnectedness/Certificates/Order20.lean: spanning trees which show that all graphs in the list of order 20
(PROOFS.md, after Theorem 5.5) are 3-leaf-connected.

Each of these graphs contains a core: H(M), and the edges between the two join vertices 18 and 19 and the vertices of T. Each port is
adjacent to 18 or to 19. For most triples there is a tree with this leaf set in the core. For the others there are a port p and two
trees that use, besides the core, only the edge from p to 18, or only the one to 19. Lean checks the trees.

usage: lean_order20.py [FILE]
"""
from __future__ import annotations

import itertools
import sys
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# the edge of M at each of the ports 0, ..., 11, as in the Lean definitions of `tetra` and `ring 1`
PORTS = {"tetra": [0, 1, 2, 0, 3, 4, 1, 3, 5, 2, 4, 5], "ring": [0, 1, 5, 0, 1, 2, 3, 4, 2, 3, 4, 5]}


def core(ports):
    edges = [e for v in range(4) for e in itertools.combinations(range(3 * v, 3 * v + 3), 2)]
    edges += [(p, 12 + t) for p, t in enumerate(ports)]
    return edges + [(t, s) for t in range(12, 18) for s in (18, 19)]


def tree(edges, a, b, c):
    """The parents and the depths of a spanning tree with root a and leaf set {a, b, c}: a path from a to b, and a path from c
    to an inner vertex of it. Depth-first search for the path from a; the vertices left over must form the path to c."""
    adj = [0] * 20
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    inner = (1 << 20) - 1 - (1 << a) - (1 << b) - (1 << c)

    @lru_cache(None)
    def rest(h, free, stem):
        """A path from h through all of `free` that ends next to a vertex of `stem`; as a list, or None."""
        if not free:
            return [] if adj[h] & stem else None
        m = adj[h] & free
        while m:
            w = (m & -m).bit_length() - 1
            m &= m - 1
            p = rest(w, free & ~(1 << w), stem)
            if p is not None:
                return [w, *p]
        return None

    def connected(free, start):
        seen = start
        while new := sum_adj(seen) & free & ~seen:
            seen |= new
        return seen & free == free

    def sum_adj(m):
        r = 0
        while m:
            r |= adj[(m & -m).bit_length() - 1]
            m &= m - 1
        return r

    seen = set()

    def walk(path, free):
        h = path[-1]
        if (h, free) in seen:
            return None
        seen.add((h, free))
        stem = inner & ~free
        if adj[h] >> b & 1 and stem and connected(free | 1 << c, 1 << c):
            leg = rest(c, free, stem)
            if leg is not None:
                leg = [c, *leg]
                end = adj[leg[-1]] & stem
                return [*path, b], [*leg, (end & -end).bit_length() - 1]
        m = adj[h] & free
        while m:
            w = (m & -m).bit_length() - 1
            m &= m - 1
            r = walk([*path, w], free & ~(1 << w))
            if r:
                return r
        return None

    found = walk([a], inner)
    if not found:
        return None
    path, leg = found
    parent, depth = {a: a}, {a: 0}
    for u, v in zip(path, path[1:]):
        parent[v], depth[v] = u, depth[u] + 1
    for u, v in reversed(list(zip(leg, leg[1:]))):
        parent[u], depth[u] = v, depth[v] + 1
    assert len(parent) == 20
    return parent, depth


def number(t):
    parent, depth = t
    return sum(parent[v] << 5 * v | depth[v] << 100 + 5 * v for v in range(20))


def rows(ports):
    edges, out, single = core(ports), [], 0
    for c in range(20):
        for b in range(c):
            for a in range(b):
                if t := tree(edges, a, b, c):
                    out.append(number(t))
                    single += 1
                    continue
                for p in range(12):
                    pair = [tree([*edges, (p, s)], a, b, c) for s in (18, 19)]
                    if all(pair):
                        out.append(number(pair[0]) | number(pair[1]) << 200 | (p + 1) << 400)
                        break
                else:
                    raise ValueError(f"no trees for {a}, {b}, {c}")
    print(f"{len(out)} triples, {single} with a tree in the core", file=sys.stderr)
    return out


def main():
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "lean/LeafConnectedness/Certificates/Order20.lean"
    text = """module

public import LeafConnectedness.Order20

/-! Spanning trees for the list of graphs on 20 vertices. Written by `checks/lean_order20.py`. -/

@[expose] public section

namespace LeafConnectedness

set_option maxRecDepth 100000
"""
    for name, ports in PORTS.items():
        edges = sum(1 << v * (v - 1) // 2 + u for u, v in map(sorted, core(ports)))
        lines = ["  [" ]
        numbers = rows(ports)
        for i, x in enumerate(numbers):
            t = f"{x:#x}" + ("," if i + 1 < len(numbers) else "]")
            if len(lines[-1]) + len(t) > 118:
                lines.append("  ")
            lines[-1] += t if lines[-1].strip() in ("", "[") else " " + t
        rows_text = "\n".join(lines)
        text += f"""
/-- The edges of the core. -/
def {name}Core : ℕ := {edges:#x}

theorem checkAll_{name} : ∃ l, Twenty.checkAll {name}Core (Twenty.table l) = true := ⟨
{rows_text},
  by decide +kernel⟩
"""
    out.write_text(text + "\nend LeafConnectedness\n")


if __name__ == "__main__":
    main()
