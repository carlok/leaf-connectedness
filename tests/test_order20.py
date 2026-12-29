"""The list of the examples of order 20 without a cover: the numbers, and one of the smallest graphs of each kind."""
import random
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "checks"))
import extremal_trees  # noqa: E402
import order20  # noqa: E402


@pytest.mark.parametrize("name, graphs, smallest", [("K4", 22974, 114), ("ring", 41782, 236)])
def test_numbers(name, graphs, smallest):
    h = order20.H[name]
    assert 2 * order20.classes(h, 3) == graphs
    assert order20.classes(h, 2) == len(list(order20.smallest(h))) == smallest


@pytest.mark.parametrize("name", ["K4", "ring"])
def test_one_of_the_smallest(name):
    h = order20.H[name]
    n = h[0]
    g = order20.graph(h, {(p, n + i % 2) for i, p in enumerate(order20.ports(h))})
    assert not order20.failing(g)
    assert len(order20.independent.parse_g6(g)) == 20


def test_construction_for_all_k():
    """The construction in the proof of Theorem 5.6 checks its own trees; here for random sets, for k = 4, 5 and 6."""
    rng = random.Random(7)
    for m in (3, 4, 5):
        for _ in range(4):
            M = extremal_trees.random_multigraph(m, rng)
            vertices = [p for v in range(2 * m) for p in extremal_trees.triangle(v)] + [("t", e) for e in range(3 * m)]
            for _ in range(100):
                extremal_trees.construct(M, rng.sample(vertices, rng.randint(2, m + 1)))
