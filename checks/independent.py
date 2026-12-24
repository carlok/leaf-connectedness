"""Checker B. Shares no code and no algorithm with the Rust checker.

Positive answers: backtracking builds an explicit spanning tree, and `tree_ok`
checks that tree against the definition alone. Negative answers: the
backtracking has exhausted every possibility. `brute_*` enumerate edge subsets
and are the ground truth for very small graphs.
"""
from __future__ import annotations

import itertools
import sys


def parse_g6(s: str) -> list[set[int]]:
    data = [ord(c) - 63 for c in s.strip()]
    n, bits = data[0], "".join(f"{x:06b}" for x in data[1:])
    if not 0 <= n <= 62 or len(data) != 1 + (n * (n - 1) // 2 + 5) // 6:
        raise ValueError(f"bad graph6 {s!r}")
    adj: list[set[int]] = [set() for _ in range(n)]
    pairs = ((u, v) for v in range(1, n) for u in range(v))
    for (u, v), b in zip(pairs, bits):
        if b == "1":
            adj[u].add(v)
            adj[v].add(u)
    return adj


def join_k2(adj):
    n = len(adj)
    return [a | {n, n + 1} for a in adj] + [set(range(n)) | {n + 1}, set(range(n + 1))]


def tree_ok(adj, edges, leaves) -> bool:
    """Definition: spanning tree of the graph whose leaf set is exactly `leaves`."""
    n = len(adj)
    if len(edges) != n - 1 or any(v not in adj[u] for u, v in edges):
        return False
    nb = {v: [] for v in range(n)}
    for u, v in edges:
        nb[u].append(v)
        nb[v].append(u)
    seen, stack = {0}, [0]
    while stack:
        for w in nb[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n and {v for v in nb if len(nb[v]) == 1} == set(leaves)


def _feasible(adj, free, heads, ends):
    """Necessary conditions for finishing: every free vertex is reachable from an
    active head and has enough usable neighbours."""
    usable = free | heads
    for v in free:
        if len(adj[v] & usable) < (1 if v in ends else 2):
            return False
    seen, stack = set(heads), list(heads)
    while stack:
        new = (adj[stack.pop()] & free) - seen
        seen |= new
        stack.extend(new)
    return free <= seen


def ham_path(adj, x, y):
    """A Hamiltonian x-y path as a vertex list, or None after exhaustive search."""
    path = [x]

    def go(free):
        h = path[-1]
        if free == {y}:
            return y in adj[h] and (path.append(y) or True)
        if not _feasible(adj, free, {h}, {y}):
            return False
        for w in sorted(adj[h] & free - {y}, key=lambda w: len(adj[w] & free)):
            path.append(w)
            if go(free - {w}):
                return True
            path.pop()
        return False

    return path if x != y and go(set(range(len(adj))) - {x}) else None


def three_leaf_tree(adj, a, b, c):
    """Edges of a spanning tree with leaf set {a,b,c}, or None (exhaustive).

    Walk from a to a branch vertex d, then from d to b, then again from d to c.
    """
    edges = []

    def walk(h, target, free, d, last):
        # extend the current leg from h towards `target`; d is the branch vertex
        ends = {target} if last else {b, c}
        heads = {h} if last else {h, d}
        if target in free and not _feasible(adj, free, heads, ends):
            return False
        for w in sorted(adj[h] & free, key=lambda w: len(adj[w] & free)):
            if w in ends and w != target:
                continue
            rest = free - {w}
            edges.append((h, w))
            if w == target:
                if last:
                    if not rest:
                        return True
                elif walk(d, c, rest, d, True):
                    return True
            elif walk(w, target, rest, d, last):
                return True
            edges.pop()
        return False

    def stem(h, free):
        if not _feasible(adj, free, {h}, {b, c}):
            return False
        if h != a and walk(h, b, free, h, False):
            return True
        for w in sorted(adj[h] & free - {b, c}, key=lambda w: len(adj[w] & free)):
            edges.append((h, w))
            if stem(w, free - {w}):
                return True
            edges.pop()
        return False

    return edges if stem(a, set(range(len(adj))) - {a}) else None


def bad_pairs(adj, first=False):
    out = []
    for x, y in itertools.combinations(range(len(adj)), 2):
        p = ham_path(adj, x, y)
        if p is None:
            out.append((x, y))
            if first:
                break
        elif not tree_ok(adj, list(zip(p, p[1:])), {x, y}):
            raise AssertionError("invalid certificate")
    return out


def bad_triples(adj, first=False):
    out = []
    for t in itertools.combinations(range(len(adj)), 3):
        e = three_leaf_tree(adj, *t)
        if e is None:
            out.append(t)
            if first:
                break
        elif not tree_ok(adj, e, t):
            raise AssertionError("invalid certificate")
    return out


def brute_leaf_sets(adj):
    """Leaf sets of all spanning trees, from the definition (tiny graphs only)."""
    n = len(adj)
    es = [(u, v) for u in range(n) for v in adj[u] if u < v]
    out = set()
    for sub in itertools.combinations(es, n - 1):
        parent = list(range(n))
        deg = [0] * n
        for u, v in sub:
            deg[u] += 1
            deg[v] += 1
            while parent[u] != u:
                u = parent[u]
            while parent[v] != v:
                v = parent[v]
            if u == v:
                break
            parent[u] = v
        else:
            out.add(frozenset(i for i in range(n) if deg[i] == 1))
    return out


def report(s: str) -> str:
    adj = parse_g6(s)
    p, t = bad_pairs(adj), bad_triples(adj)
    m = sum(map(len, adj)) // 2
    return f"{s} {len(adj)} {m} {int(not p)} {int(not t)} {len(p)} {len(t)}"


if __name__ == "__main__":
    from multiprocessing import Pool

    sys.setrecursionlimit(10000)
    with Pool(8) as pool:
        for line in pool.imap(report, (l.strip() for l in sys.stdin), chunksize=16):
            print(line)
