"""The 18-vertex H of the paper (subdivide K4, blow each original vertex up to a
triangle) and G = H v K2, as graph6."""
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


def join_k2(n, edges):
    return n + 2, list(edges) + [(v, w) for v in range(n) for w in (n, n + 1)] + [(n, n + 1)]


if __name__ == "__main__":
    n, e = paper_h()
    print(to_g6(n, e))
    print(to_g6(*join_k2(n, e)))
