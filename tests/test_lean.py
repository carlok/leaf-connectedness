"""The graph in the Lean files is the one in data/, and the theorems named in the documents are audited."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
sys.path.insert(0, str(ROOT / "checks"))
import independent as B  # noqa: E402


def test_paper_graph_is_the_one_in_data():
    text = (LEAN / "LeafConnectedness/Extremal.lean").read_text()
    block = text.split("def paperEdges")[1].split("]")[0]
    edges = {(int(u), int(v)) for u, v in re.findall(r"\((\d+), (\d+)\)", block)}
    adj = B.parse_g6((ROOT / "data/paper.g6").read_text().split()[0])
    assert edges == {(u, v) for u in range(len(adj)) for v in adj[u] if u < v}


def test_named_theorems_are_audited():
    """Audit.lean prints the axioms of each of them, so Lean fails if one does not exist."""
    audited = set(re.findall(r"^#print axioms LeafConnectedness\.(\S+)", (LEAN / "Audit.lean").read_text(), re.M))
    proofs = re.findall(r"`([^`]+)`", " ".join(re.findall(r"\[(`[^\]]*`)\]", (ROOT / "PROOFS.md").read_text())))
    table = (LEAN / "README.md").read_text().split("## Statements")[1].split("\n## ")[0]
    named = proofs + [n for row in table.splitlines() if row.startswith("| ") for n in re.findall(r"`([^`]+)`", row.split("|")[2])]
    assert len(named) > 30
    assert not set(named) - audited
