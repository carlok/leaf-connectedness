"""The graph in the Lean files is the one in data/, and the theorems named in the documents are audited."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
sys.path.insert(0, str(ROOT / "checks"))
import independent as B  # noqa: E402
import known  # noqa: E402


def test_paper_graph_is_the_one_in_data():
    text = (LEAN / "LeafConnectedness/Extremal.lean").read_text()
    block = text.split("def paperEdges")[1].split("]")[0]
    edges = {(int(u), int(v)) for u, v in re.findall(r"\((\d+), (\d+)\)", block)}
    adj = B.parse_g6((ROOT / "data/paper.g6").read_text().split()[0])
    assert edges == {(u, v) for u in range(len(adj)) for v in adj[u] if u < v}


def test_core_of_the_list_of_order_20():
    """The edges in `tetraCore` and `ringCore` are those of the graphs in data/, except the ones that can be missing."""
    text = (LEAN / "LeafConnectedness/Certificates/Order20.lean").read_text()
    for name, h in (("tetra", known.paper_h()), ("ring", known.ring_h())):
        x = int(re.search(rf"def {name}Core : ℕ := (0x[0-9a-f]+)", text)[1], 16)
        core = {(u, v) for v in range(20) for u in range(v) if x >> (v * (v - 1) // 2 + u) & 1}
        # ports 0-11, edges of the multigraph 12-17, the two join vertices 18 and 19
        assert {(u, v) for u, v in core if v >= 18} == {(u, v) for u in range(12, 18) for v in (18, 19)}
        ours, given = ({frozenset(e) for e in edges} for edges in ([e for e in core if e[1] < 18], h[1]))
        assert isomorphic(ours, given)


def isomorphic(a, b):
    """Graphs on 18 vertices, by backtracking along a search of the first one."""
    na, nb = ({v: {w for e in x if v in e for w in e if w != v} for v in range(18)} for x in (a, b))
    order = [0]
    for v in order:
        order += sorted(na[v] - set(order))

    def extend(image):
        if len(image) == 18:
            return True
        v = order[len(image)]
        return any(
            extend([*image, w])
            for w in set(range(18)) - set(image)
            if len(na[v]) == len(nb[w]) and all((u in na[v]) == (x in nb[w]) for u, x in zip(order, image))
        )

    return len(order) == 18 and extend([])


def test_named_theorems_are_audited():
    """Audit.lean prints the axioms of each of them, so Lean fails if one does not exist."""
    audited = set(re.findall(r"^#print axioms LeafConnectedness\.(\S+)", (LEAN / "Audit.lean").read_text(), re.M))
    proofs = re.findall(r"`([^`]+)`", " ".join(re.findall(r"\[(`[^\]]*`)\]", (ROOT / "PROOFS.md").read_text())))
    table = (LEAN / "README.md").read_text().split("## Statements")[1].split("\n## ")[0]
    named = proofs + [n for row in table.splitlines() if row.startswith("| ") for n in re.findall(r"`([^`]+)`", row.split("|")[2])]
    assert len(named) > 30
    assert not set(named) - audited
