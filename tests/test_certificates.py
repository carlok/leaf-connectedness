"""Gates for the skeleton search: certificates verify, tampered ones do not, and the
positive control agrees with enumeration."""
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "checks"))
import certify  # noqa: E402
import independent as B  # noqa: E402
import shapes  # noqa: E402

CEGAR = ROOT / "target/release/cegar"
GENG = ROOT / "third_party/nauty2_9_3/geng"
pytestmark = pytest.mark.skipif(not CEGAR.exists(), reason="needs `make sat`")


def name(shape):
    return ",".join(map(str, shape))


def cegar(shape, out, *extra):
    r = subprocess.run([CEGAR, name(shape), out, *extra], capture_output=True, text=True, check=True)
    return r.stdout.split("exempt=")[1].split()[1:]


@pytest.mark.parametrize("n", range(5, 13))
def test_every_shape_unsat_and_certified(n, tmp_path):
    for s in shapes.shapes(n):
        assert cegar(s, tmp_path) == ["UNSAT"]
        assert certify.certify(tmp_path, name(s)).endswith("VERIFIED")


def test_split_proof_is_certified(tmp_path):
    """A tiny conflict limit forces many pieces; the result is the same."""
    assert cegar((8, 4), tmp_path) == ["UNSAT"]
    line = certify.certify(tmp_path, "8,4", limit=200)
    assert line.endswith("VERIFIED") and int(line.split("pieces=")[1].split()[0]) > 3


def test_segments_are_checked():
    """x1..x3 with all eight sign patterns, refuted by six lemmas and the empty clause."""
    cl = [f"{a} {b} {c}" for a in (1, -1) for b in (2, -2) for c in (3, -3)]
    lem = [certify.literals(x) for x in ("1 2", "1 -2", "-1 2", "-1 -2", "1", "-1", "")]
    seg = ["1 2|", "3 4|", "5 6|", "7 8|", "| 0 1", "| 2 3", "| 4 5"]
    assert certify.check_segments(3, cl, lem, seg, 1) == set(range(8))
    two = ["1 2 3 4|", "5 6 7 8|", "| 0 1 2 3", "| 4 5"]
    assert certify.check_segments(3, cl, lem, two, 2) == set(range(8))

    def bad(cl=cl, lem=lem, seg=seg):
        with pytest.raises(AssertionError):
            certify.check_segments(3, cl, lem, seg, 1)

    bad(seg=["1|", *seg[1:]])  # too few clauses for the lemma
    bad(seg=["| 0", *seg[1:]])  # a lemma that assumes itself
    bad(seg=["| 4", *seg[1:]])  # or a later one
    bad(seg=seg[:-1])  # a segment left out
    bad(lem=lem[:-1], seg=seg[:-1])  # no empty clause
    bad(lem=[certify.literals("1"), *lem[1:]])  # a wrong lemma
    bad(cl=["1 2 3", "1 2 3", *cl[2:]])  # a changed input clause


def test_lemma_file(tmp_path):
    f = tmp_path / "lemmas"
    f.write_text("1 -2 0\n3 0\n0\n")
    x = certify.Lemmas(f)
    assert len(x) == 3 and x[0] == (0, 3) and x[-1] == () and x[1:5] == [(4,), ()]


def test_saved_piece_is_tied_to_its_clauses(tmp_path):
    cegar((8, 4), tmp_path)
    assert certify.certify(tmp_path, "8,4").endswith("VERIFIED")
    f = tmp_path / "8_4.cls"
    f.write_text("".join(x for x in f.read_text().splitlines(True) if not x.startswith("H")))
    certify.read.cache_clear()
    with pytest.raises(AssertionError, match="cadical returned 10"):
        certify.certify(tmp_path, "8,4")


def test_cover_check():
    good = [(1, 2), (1, -2), (-1, 3), (-1, -3)]
    assert certify.covers([()]) and certify.covers(good)
    assert not certify.covers([]) and not certify.covers(good[:3])
    assert not certify.covers([*good[:3], good[2]])  # shares add up, but one is repeated
    assert not certify.covers([(1,), (2,)])
    assert not certify.covers([(1, 1), (1, -1), (-1,)])


def test_missing_clauses_are_noticed(tmp_path):
    """Without the H clauses the problem has solutions, so nothing can be certified."""
    cegar((8, 4), tmp_path)
    f = tmp_path / "8_4.cls"
    f.write_text("".join(x for x in f.read_text().splitlines(True) if not x.startswith("H")))
    with pytest.raises(AssertionError, match="cadical returned 10"):
        certify.certify(tmp_path, "8,4")


def test_shapes_are_all_partitions():
    # independent count: multisets of cycle lengths >= 3 with total n - a, a >= 2
    def parts(t, least):
        return 1 if t == 0 else sum(parts(t - c, c) for c in range(least, t + 1))

    for n in range(5, 20):
        got = shapes.shapes(n)
        assert len(got) == len(set(got)) == sum(parts(n - a, 3) for a in range(2, n - 2))
        assert all(sum(s) == n for s in got)


@pytest.mark.parametrize("tag,flip", [("H", False), ("C", True), ("N", False), ("B", False)])
def test_tampered_clause_is_rejected(tag, flip, tmp_path):
    """Flip the sign of the first literal, or leave it out."""
    cegar((9, 3), tmp_path)
    f = tmp_path / "9_3.cls"
    lines = f.read_text().splitlines()
    i = next(i for i, line in enumerate(lines) if line.startswith(tag))
    head, lits = lines[i].split(" : ")
    lits = lits.split()
    lits = [str(-int(lits[0]))] + lits[1:] if flip else lits[1:]
    lines[i] = head + " : " + " ".join(lits)
    f.write_text("\n".join(lines) + "\n")
    with pytest.raises(AssertionError):
        certify.check_clauses("9,3", f)


@pytest.mark.skipif(not GENG.exists(), reason="run `make nauty`")
@pytest.mark.parametrize("n", [8, 9])
def test_relaxed_problem_matches_enumeration(n, tmp_path):
    """Without the triples containing both x and y there are solutions. The shapes for
    which SAT finds one are exactly those found by enumerating all graphs."""
    gs = subprocess.run([GENG, "-q", "-c", "-d4", str(n)], capture_output=True, text=True, check=True).stdout
    truth = subprocess.run(
        [ROOT / "target/release/shapes_true"], input=gs, capture_output=True, text=True, check=True
    ).stdout.split()
    found = []
    for s in shapes.shapes(n):
        r = cegar(s, tmp_path, "--exempt-xyw")
        if r[0] == "FOUND":
            found.append(name(s))
            adj = B.parse_g6(r[1])
            assert (0, 1) in B.bad_pairs(adj)
            assert all(t[:2] == (0, 1) for t in B.bad_triples(adj))
    assert sorted(found) == sorted(truth) != []
