"""The construction in the proof of Theorem 5.6 (PROOFS.md), as a program, and a check of its results.

M is a connected cubic multigraph without a bridge on 2m vertices, m >= 3. Vertices of the graph: ports ("p", v, a) with v a vertex of M and
a = 0, 1, 2; ("t", e) for the edges e of M; hubs ("s", 0), ("s", 1), ... For a set Z of i+1 ports and vertices ("t", e), 1 <= i <= m,
`construct` gives a spanning tree on the ports, the vertices ("t", e) and i hubs such that
  - the leaves are Z and a set W of at most m-i vertices ("t", e),
  - at most i-1 edges join a hub to a port, and none joins two hubs.

usage: extremal_trees.py            all sets Z for the five multigraphs with m = 3, random ones for m = 4, ..., 8
"""
from __future__ import annotations

import itertools
import random

import multigraphs


class Multigraph:
    def __init__(self, n, edges):
        self.n, self.edges = n, list(edges)
        self.at = [[] for _ in range(n)]  # at v: the edges at its ports
        self.ports = {e: [] for e in range(len(edges))}
        for e, uv in enumerate(self.edges):
            for v in uv:
                self.ports[e].append(("p", v, len(self.at[v])))
                self.at[v].append(e)

    def tree(self, avoid, inside=None):
        """The edges of a spanning tree (of the part `inside`) without the edges in `avoid`, or None."""
        todo = set(range(self.n)) if inside is None else set(inside)
        seen, out = {min(todo)}, set()
        while seen != todo:
            e = next((e for e, (u, v) in enumerate(self.edges)
                      if e not in avoid and {u, v} <= todo and (u in seen) != (v in seen)), None)
            if e is None:
                return None
            out.add(e)
            seen |= set(self.edges[e])
        return out

    def side(self, q, v):
        """The vertices that the edges q join to v."""
        seen, stack = {v}, [v]
        while stack:
            u = stack.pop()
            for e in self.at[u]:
                if e in q:
                    for w in self.edges[e]:
                        if w not in seen:
                            seen.add(w)
                            stack.append(w)
        return seen

    def orient(self, edges, first=()):
        """A head port for each of these edges, at most one at each vertex. They form paths and cycles. `first`: ports that are heads; the
        orientation of a path or cycle follows from the first port that is given. ("away", v): v is an end of a path and no head."""
        head, left = {}, set(edges)

        def follow(e, port):
            """e gets this head port; go on in both directions"""
            head[e] = port
            left.discard(e)
            v = port[1]
            for f in self.at[v]:  # the next edge starts at v
                if f in left:
                    follow(f, next(q for q in self.ports[f] if q[1] != v or self.ports[f][0][1] == self.ports[f][1][1]))
            u = next(q for q in self.ports[e] if q != port)[1]
            for f in self.at[u]:  # the edge before e has its head at u
                if f in left:
                    follow(f, next(q for q in self.ports[f] if q[1] == u))

        for x in first:
            if x[0] == "away":
                for f in self.at[x[1]]:
                    if f in left:
                        follow(f, next(q for q in self.ports[f] if q[1] != x[1]))
            else:
                e = self.at[x[1]][x[2]]
                if e in left:
                    follow(e, x)
        while left:
            e = min(left)
            follow(e, self.ports[e][0])
        heads = [p[1] for p in head.values()]
        assert len(set(heads)) == len(heads), "two heads"
        return head


class Tree:
    def __init__(self):
        self.nb = {}

    def add(self, u, v):
        self.nb.setdefault(u, set()).add(v)
        self.nb.setdefault(v, set()).add(u)

    def cut(self, u, v):
        self.nb[u].remove(v)
        self.nb[v].remove(u)

    def leaves(self):
        return {v for v, w in self.nb.items() if len(w) == 1}


def triangle(v):
    return [("p", v, a) for a in range(3)]


def standard(M, q, head, centre=None):
    """The first tree in the proof of 5.3: leaves ("t", e) for the edges e that are not in q."""
    r = Tree()
    for e in range(len(M.edges)):
        for p in M.ports[e]:
            r.nb.setdefault(p, set())
            if e in q or head[e] != p:
                r.add(("t", e), p)
    heads = {p[1]: p for p in head.values()}
    for v in range(M.n):
        c = heads.get(v) or (centre or {}).get(v) or ("p", v, 0)
        for p in triangle(v):
            if p != c:
                r.add(c, p)
    return r, set(range(M.n)) - set(heads)


def hang(r, p):
    """p leaves its triangle and hangs on its vertex of T; the other two ports are joined."""
    a, b = (x for x in triangle(p[1]) if x != p)
    for x in (a, b):
        if x in r.nb[p]:
            r.cut(p, x)
    if b not in r.nb[a]:
        r.add(a, b)


def pendant(r, p):
    """p is joined only to one port of its triangle, and this one to the third."""
    a, b = (x for x in triangle(p[1]) if x != p)
    if b in r.nb[p] and a in r.nb[p]:
        r.cut(p, b)
        r.add(a, b)


def edge_of(M, z):
    return z[1] if z[0] == "t" else M.at[z[1]][z[2]]


S = ("s", 0)


def insert_by_cut(M, r, q, head, free, forbidden):
    """Cut the tree at a vertex j of M without a head, and join the parts by S."""
    for j in sorted(free):
        for g in M.at[j]:
            if g not in q:
                continue
            side = M.side(q - {g}, j)
            for e in head:
                tail = next(p for p in M.ports[e] if p != head[e])
                if e not in forbidden and tail[1] in side:
                    c = next(p for p in M.ports[g] if p[1] == j)
                    for x in triangle(j):  # c is the centre of the triangle
                        for y in triangle(j):
                            if y in r.nb[x]:
                                r.cut(x, y)
                    for x in triangle(j):
                        if x != c:
                            r.add(c, x)
                    r.cut(("t", g), c)
                    r.add(S, ("t", g))
                    r.add(S, ("t", e))
                    return
    raise AssertionError("no place to cut")


def first_hub(M, z1, z2):
    """Lemma A: one hub that is adjacent to vertices of T only."""
    if z1[0] == "p" and z2[0] == "t":
        z1, z2 = z2, z1
    e1, e2 = edge_of(M, z1), edge_of(M, z2)
    E = set(range(len(M.edges)))
    if e1 == e2:
        q = M.tree({e1})
        if z1[0] == "t":
            head = M.orient(E - q, [z2])
            r, free = standard(M, q, head)
            pendant(r, z2)
            insert_by_cut(M, r, q, head, free, {e1})
        else:
            head = M.orient(E - q, [z1])
            r, free = standard(M, q, head, {z2[1]: next(x for x in triangle(z2[1]) if x != z2)})
            hang(r, z1)
            r.add(z1, ("t", e1))
            r.cut(("t", e1), z2)
            r.add(S, ("t", e1))
            r.add(S, ("t", min(set(head) - {e1})))
        return r
    q = M.tree({e1, e2})
    if q is not None:
        head = M.orient(E - q, [z for z in (z1, z2) if z[0] == "p"])
        if all(z[0] == "t" or head[edge_of(M, z)] == z for z in (z1, z2)):
            r, free = standard(M, q, head)
            for z in (z1, z2):
                if z[0] == "p":
                    hang(r, z)
                    r.add(z, ("t", edge_of(M, z)))
            insert_by_cut(M, r, q, head, free, {e1, e2})
            return r
        # both are ports, z1 is a head and z2 is not
        r, free = standard(M, q, head, {z2[1]: next(x for x in triangle(z2[1]) if x != z2)})
        hang(r, z1)
        r.add(z1, ("t", e1))
        r.cut(z2, ("t", e2))
        r.add(S, ("t", e2))
        r.add(S, ("t", min(set(head) - {e1, e2})))
        return r
    # {e1, e2} is an edge cut
    if z1[0] == "t" and z2[0] == "p":
        z1, z2, e1, e2 = z2, z1, e2, e1
    c1 = M.side(E - {e1, e2}, z1[1] if z1[0] == "p" else M.edges[e1][0])
    c2 = set(range(M.n)) - c1
    q = M.tree({e1, e2}, c1) | M.tree({e1, e2}, c2) | {e2}
    n1, n2 = ({e for e in E - q if set(M.edges[e]) <= c} for c in (c1, c2))
    u1, u2 = (next(p for p in M.ports[e1] if p[1] in c) for c in (c1, c2))
    w1, w2 = (next(p for p in M.ports[e2] if p[1] in c) for c in (c1, c2))
    assert u1[1] != w1[1] and u2[1] != w2[1] and n1 and n2
    l1, l2 = ("t", min(n1)), ("t", min(n2))
    if z2 == w1:
        head = {**M.orient(n1, [("away", w1[1])]), **M.orient(n2, [("away", u2[1])]), e1: u2}
        r, free = standard(M, q, head, {u1[1]: next(x for x in triangle(u1[1]) if x != u1)})
        r.cut(u1, ("t", e1))
        assert w1[1] in free
        hang(r, w1)
        r.add(S, ("t", e1))
    else:
        head = {**M.orient(n1, [("away", u1[1])]), **M.orient(n2, [("away", w2[1])]), e1: u1}
        r, free = standard(M, q, head, {w2[1]: w2})
        assert w2[1] in free
        if z1[0] == "p":
            hang(r, z1)
            r.add(z1, ("t", e1))
        if z2[0] == "p":
            assert z2 == w2
            hang(r, w2)
        else:
            r.cut(("t", e2), w2)
    r.add(S, l1)
    r.add(S, l2)
    return r


def next_hub(M, r, Z, z, s):
    """Lemma B: one more hub s and one more leaf z."""
    W = {v for v in r.leaves() if v not in Z}
    assert all(v[0] == "t" for v in W)

    def subdivide():
        t, p = next((v, w) for v in sorted(r.nb) if v[0] == "t" for w in sorted(r.nb[v]) if w[0] == "p")
        r.cut(t, p)
        r.add(t, s)
        r.add(s, p)

    if z in W:
        subdivide()
        return
    root = min(W) if W else min(("t", e) for e in range(len(M.edges)) if ("t", e) not in Z and ("t", e) != z)
    parent, stack = {root: None}, [root]
    while stack:
        u = stack.pop()
        for w in r.nb[u]:
            if w != parent[u]:
                parent[w] = u
                stack.append(w)
    children = [w for w in r.nb[z] if w != parent[z]]
    for c in children:
        r.cut(z, c)
    rest = [c for c in children if c[0] != "s"]
    for c in children:
        if c[0] == "s":
            r.add(root, c)
    if z[0] == "t":
        assert len(rest) <= 1, "two ports below a vertex of T"
    tri = sorted((c for c in rest if c[0] == "p"), key=lambda c: c in Z)
    if len(tri) == 2 and tri[0] not in Z:  # if both are leaves, both are joined to s
        r.add(tri[0], tri[1])
        rest.remove(tri[1])
    for c in rest:
        r.add(s, c)
    if rest:
        r.add(s, root)
    else:
        subdivide()


def construct(M, Z):
    Z = list(Z)
    r = first_hub(M, Z[0], Z[1])
    check(M, r, Z[:2], 1)
    for i in range(2, len(Z)):
        next_hub(M, r, Z[:i], Z[i], ("s", i - 1))
        check(M, r, Z[: i + 1], i)
    return r


def check(M, r, Z, i):
    m = M.n // 2
    assert set(r.nb) == {p for v in range(M.n) for p in triangle(v)} | {("t", e) for e in range(3 * m)} | {("s", j) for j in range(i)}
    seen, stack = {S}, [S]
    while stack:
        for w in r.nb[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    assert len(seen) == len(r.nb) and sum(map(len, r.nb.values())) == 2 * len(r.nb) - 2, "not a tree"
    hub_ports = 0
    for u, nb in r.nb.items():
        for w in nb:
            kinds = u[0] + w[0]
            if kinds == "pp":
                assert u[1] == w[1]
            elif kinds == "pt":
                assert M.at[u[1]][u[2]] == w[1]
            elif kinds == "ps":
                hub_ports += 1
            else:
                assert kinds in ("tp", "ts", "st", "sp"), kinds
    leaves = r.leaves()
    W = leaves - set(Z)
    assert set(Z) <= leaves and all(v[0] == "t" for v in W), "leaves"
    assert len(W) <= m - i, "too many leaves"
    assert hub_ports <= i - 1, "too many edges between hubs and ports"


def random_multigraph(m, rng):
    while True:
        ends = [v for v in range(2 * m) for _ in range(3)]
        rng.shuffle(ends)
        edges = [tuple(sorted(ends[2 * i : 2 * i + 2])) for i in range(3 * m)]
        if any(u == v for u, v in edges):
            continue
        M = Multigraph(2 * m, edges)
        if all(M.tree({e}) is not None for e in range(3 * m)):
            return M


def main():
    for g in multigraphs.cubic_multigraphs(6):
        if multigraphs.connected(6, g) and multigraphs.bridgeless(6, g):
            M, count = Multigraph(6, g), 0
            H = [p for v in range(6) for p in triangle(v)] + [("t", e) for e in range(9)]
            for i in (1, 2, 3):
                for Z in itertools.combinations(H, i + 1):
                    construct(M, Z)
                    count += 1
            print(" ".join(f"{u}{v}" for u, v in g), count, "sets", flush=True)
    rng = random.Random(1)
    for m in range(4, 9):
        count = 0
        for _ in range(60):
            M = random_multigraph(m, rng)
            H = [p for v in range(2 * m) for p in triangle(v)] + [("t", e) for e in range(3 * m)]
            for _ in range(150):
                construct(M, rng.sample(H, rng.randint(2, m + 1)))
                count += 1
        print(f"m = {m}: {count} random sets", flush=True)


if __name__ == "__main__":
    main()
