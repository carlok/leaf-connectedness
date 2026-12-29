"""The 3-leaf-connected graphs of order 20 in which some pair of vertices has no cover (PROOFS.md, Theorem 5.5).

They arise from the two graphs of known.py by deleting, possibly, the edge between the two join vertices, and at each of
the 12 ports (the vertices of the triangles) at most one of its two edges to the join vertices. Being 3-leaf-connected is
inherited by graphs with more edges, so it is enough to check the smallest of them: 2^12 for each of the two graphs, and
one for each class under the automorphisms.

usage: order20.py          the numbers, up to isomorphism
       order20.py g6       the smallest graphs, one of each class, as graph6
       order20.py check    checker B on these graphs, and on the graphs with an edge of a triangle deleted
Checker A: order20.py g6 | target/release/lc g
"""
import itertools
import sys
from concurrent.futures import ProcessPoolExecutor

import independent
import known

H = {"K4": known.paper_h(), "ring": known.ring_h()}


def ports(h):
    n, edges = h
    return [v for v in range(n) if sum(v in e for e in edges) == 3]


def automorphisms(h):
    n, edges = h
    adj = [{w for e in edges if v in e for w in e if w != v} for v in range(n)]
    order = [0]
    for v in order:
        order += sorted(adj[v] - set(order))
    out = []

    def extend(image):
        if len(image) == n:
            out.append(dict(zip(order, image)))
            return
        v = order[len(image)]
        for w in set(range(n)) - set(image):
            if len(adj[w]) == len(adj[v]) and all((u in adj[v]) == (x in adj[w]) for u, x in zip(order, image)):
                extend([*image, w])

    extend([])
    return out


def classes(h, colours):
    """The number of maps from the ports to {no edge deleted, first, second} (or to the last two), up to automorphisms of
    H and the exchange of the join vertices. By Burnside's lemma: count the maps that are fixed."""
    group, total = automorphisms(h), 0
    for g in group:
        fixed, swapped, seen = 1, 1, set()
        for p in ports(h):
            length = 0
            while p not in seen:
                seen.add(p)
                p, length = g[p], length + 1
            if length:
                fixed *= colours
                # a cycle is constant "none", or alternates between the two join vertices
                swapped *= colours - 2 + 2 * (length % 2 == 0)
        total += fixed + swapped
    assert total % (2 * len(group)) == 0
    return total // (2 * len(group))


def smallest(h):
    """One of each class of the maps from the ports to the two join vertices."""
    ps = ports(h)
    at = {p: i for i, p in enumerate(ps)}
    moves = [[at[g[p]] for p in ps] for g in automorphisms(h)]
    seen = set()
    for f in itertools.product((0, 1), repeat=len(ps)):
        if f not in seen:
            yield f
            for m in moves:
                image = tuple(f[i] for i in m)
                seen |= {image, tuple(1 - x for x in image)}


def graph(h, deleted):
    """H v K2 without the edge of K2 and without these edges."""
    n, edges = h
    edges = [*edges, *((v, w) for v in range(n) for w in (n, n + 1))]
    return known.to_g6(n + 2, [e for e in edges if e not in deleted])


def minimal_graphs():
    return [graph(h, {(p, h[0] + x) for p, x in zip(ports(h), f)}) for h in H.values() for f in smallest(h)]


def without_triangle_edge():
    """All other edges are there, except the one between the join vertices."""
    return [graph(h, {e}) for h in H.values() for e in h[1] if set(e) <= set(ports(h))]


def failing(g6):
    return independent.bad_triples(independent.parse_g6(g6), first=True)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "g6":
        print("\n".join(minimal_graphs()))
        return
    for name, h in H.items():
        print(f"{name}: {len(automorphisms(h))} automorphisms of H, {2 * classes(h, 3)} graphs, {classes(h, 2)} of them smallest")
    if mode == "check":
        small, bad = minimal_graphs(), without_triangle_edge()
        with ProcessPoolExecutor() as pool:
            good = sum(not t for t in pool.map(failing, small))
            fail = sum(bool(t) for t in pool.map(failing, bad))
        print(f"smallest graphs: {good} of {len(small)} are 3-leaf-connected")
        print(f"an edge of a triangle deleted: {fail} of {len(bad)} are not")
        if good < len(small) or fail < len(bad):
            sys.exit(1)


if __name__ == "__main__":
    main()
