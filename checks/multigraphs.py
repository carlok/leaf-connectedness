"""Connected cubic multigraphs without a bridge on n = 2, 4, 6 vertices, up to isomorphism. By PROOFS.md, 5.4, the
ones on 2(k-1) vertices give the edge-maximal k-leaf-connected graphs of order 10(k-1) with a pair without a cover.
A multigraph is a sorted tuple of edges (u, v) with u <= v; a loop is an edge (v, v)."""
import itertools


def cubic_multigraphs(n):
    """All of them, loops allowed, one per isomorphism class, connected or not."""
    found = set()

    def fill(degree, edges):
        u = next((v for v in range(n) if degree[v] < 3), None)
        if u is None:
            found.add(min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in edges))
                          for p in itertools.permutations(range(n))))
            return
        for v in range(u, n):
            d = list(degree)
            d[u] += 1
            d[v] += 1
            if max(d) <= 3 and (not edges or (u, v) >= edges[-1]):
                fill(d, edges + [(u, v)])

    fill([0] * n, [])
    return sorted(found)


def connected(n, edges):
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for a, b in edges:
            for v, w in ((a, b), (b, a)):
                if v == u and w not in seen:
                    seen.add(w)
                    stack.append(w)
    return len(seen) == n


def bridgeless(n, edges):
    return all(connected(n, edges[:i] + edges[i + 1:]) for i in range(len(edges)))


if __name__ == "__main__":
    for n in (2, 4, 6):
        graphs = [g for g in cubic_multigraphs(n) if connected(n, g)]
        good = [g for g in graphs if bridgeless(n, g)]
        print(f"{n} vertices: {len(graphs)} connected, {len(good)} of them without a bridge")
        for g in good:
            print("  ", " ".join(f"{u}{v}" for u, v in g))
