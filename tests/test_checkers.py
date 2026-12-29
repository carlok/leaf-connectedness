"""Gates: both checkers against each other, against brute force, and Prop. A.2."""
import itertools
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "checks"))
import independent as B  # noqa: E402
import known  # noqa: E402
import multigraphs  # noqa: E402

LC = ROOT / "target/release/lc"
GENG = Path(os.environ.get("GENG", ROOT / "third_party/nauty2_9_3/geng"))
needs_geng = pytest.mark.skipif(not GENG.exists(), reason="run `make nauty`")
MULTIGRAPHS = {2: 2, 4: 5, 6: 17}  # connected and cubic, with loops: OEIS A005967
GRAPHS = {4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346}  # OEIS A000088
CONNECTED = {4: 6, 5: 21, 6: 112, 7: 853}  # OEIS A001349


def geng(*args):
    return subprocess.run([GENG, "-q", *map(str, args)], capture_output=True, text=True, check=True).stdout.split()


def lc(mode, lines):
    out = subprocess.run([LC, mode], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True).stdout
    return [l.split() for l in out.splitlines()]


@pytest.mark.parametrize("graph, file", [(known.paper_h, "paper.g6"), (known.ring_h, "second.g6")])
def test_examples_of_order_20_both_checkers(graph, file):
    h, g = known.to_g6(*graph()), known.to_g6(*known.join_k2(*graph()))
    assert [h, g] == (ROOT / "data" / file).read_text().split()
    a = lc("g", [g])[0]
    assert a == B.report(g).split() == [g, "20", "61", "0", "1", "1", "0"]
    assert B.bad_pairs(B.parse_g6(g)) == [(18, 19)]
    assert lc("h", [h])[0][1:] == ["18", "24", "0", "0", "1"]


def test_multigraphs():
    for n, count in MULTIGRAPHS.items():
        graphs = [g for g in multigraphs.cubic_multigraphs(n) if multigraphs.connected(n, g)]
        assert len(graphs) == count
        good = [g for g in graphs if multigraphs.bridgeless(n, g)]
        assert len(good) == {2: 1, 4: 2, 6: 5}[n]
        if n == 4:  # each of them gives an example of order 20
            for g in good:
                adj = B.parse_g6(known.to_g6(*known.join_k2(*known.inflate(4, g))))
                assert (B.bad_pairs(adj), B.bad_triples(adj)) == ([(18, 19)], [])


@needs_geng
@pytest.mark.parametrize("n", [4, 5, 6, 7])
def test_checkers_agree_on_all_graphs(n):
    gs = geng(n)
    assert len(gs) == GRAPHS[n]
    assert [" ".join(r) for r in lc("g", gs)] == [B.report(g) for g in gs]


@needs_geng
@pytest.mark.parametrize("n", [4, 5, 6])
def test_against_brute_force(n):
    for g in geng(n):
        adj = B.parse_g6(g)
        sets = B.brute_leaf_sets(adj)
        for k, bad in ((2, B.bad_pairs(adj)), (3, B.bad_triples(adj))):
            assert bad == [s for s in itertools.combinations(range(n), k) if frozenset(s) not in sets]


@needs_geng
@pytest.mark.parametrize("n", [4, 5, 6, 7])
def test_prop_a2_parts(n):
    """On every connected H: P(2) of H v K2 iff H traceable, and P(3) of H v K2 iff
    every vertex of H is a leaf of a spanning tree of H with at most 3 leaves.
    Together these give Prop. A.2; tested apart, because no H this small has
    P(3) and not P(2), which would make a test of the statement itself vacuous."""
    hs = geng("-c", n)
    assert len(hs) == CONNECTED[n]
    joins = [r[0] for r in lc("join", hs)]
    for h, g in zip(lc("h", hs), lc("g", joins)):
        traceable, unleafable, good = int(h[3]), int(h[4]), int(h[5])
        p2, p3 = int(g[3]), int(g[4])
        assert p2 == traceable
        assert p3 == (unleafable == 0)
        assert good == (p3 and not p2)
