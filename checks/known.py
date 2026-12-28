"""The two examples of order 20 that have no cover, as graph6: H and G = H v K2. Subdivide the edges of a cubic
multigraph on four vertices and blow each vertex up to a triangle; H is the result. K4 gives the graph of the
paper, and the ring with two double edges the second example."""
import itertools


def to_g6(n, edges):
    es = {frozenset(e) for e in edges}
    bits = "".join("1" if frozenset((u, v)) in es else "0" for v in range(1, n) for u in range(v))
    bits += "0" * (-len(bits) % 6)
    return chr(n + 63) + "".join(chr(int(bits[i:i + 6], 2) + 63) for i in range(0, len(bits), 6))


def paper_h():
    ids = {}
    edges = []
    def name(x):
        return ids.setdefault(x, len(ids))
    for v in range(4):
        corners = [name(("t", v, w)) for w in range(4) if w != v]
        edges += itertools.combinations(corners, 2)
    for u, w in itertools.combinations(range(4), 2):
        s = name(("s", u, w))
        edges += [(s, name(("t", u, w))), (s, name(("t", w, u)))]
    return len(ids), edges


def inflate(m, multi_edges):
    """Ports 3v, 3v+1, 3v+2 for each vertex v, in the order in which its edges are listed; then one vertex per edge."""
    free = [3 * v for v in range(m)]
    edges = [e for v in range(m) for e in itertools.combinations(range(3 * v, 3 * v + 3), 2)]
    for i, ends in enumerate(multi_edges):
        for v in ends:
            edges.append((free[v], 3 * m + i))
            free[v] += 1
    assert free == [3 * v + 3 for v in range(m)]
    return 3 * m + len(multi_edges), edges


def ring_h():
    return inflate(4, [(0, 1), (0, 1), (1, 2), (2, 3), (2, 3), (3, 0)])


def join_k2(n, edges):
    return n + 2, list(edges) + [(v, w) for v in range(n) for w in (n, n + 1)] + [(n, n + 1)]


if __name__ == "__main__":
    for n, e in (paper_h(), ring_h()):
        print(to_g6(n, e))
        print(to_g6(*join_k2(n, e)))
