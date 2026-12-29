"""Control for the certificates in Lean: change one digit at random and see whether the kernel still accepts.

Takes the certificate of the shape 5,4 (order 9). A changed certificate may be accepted only if the changed digit
does not matter, i.e. the description still gives the same clause. Run it after `lake build`.

usage: lean_corrupt.py [N]
"""
from __future__ import annotations

import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / "lean"


def read(x):
    """A description of a clause, as `Fast.read` in Checker.lean reads it."""
    def digits(k, x):
        out = []
        while k and x % 16:
            out.append(x % 16)
            k, x = k - 1, x // 16
        return out

    tag, y = min(x % 16, 2), x // 16
    if tag == 2:
        return tag, digits(4, y)
    lists, r, y = [], y % 16, y // 16
    while r and y % 16:
        k = y % 16 - 1
        lists.append(digits(k, y // 16))
        r, y = r - 1, y // 16 ** (k + 1)
    return tag, lists


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    text = (LEAN / "LeafConnectedness/Certificates/Order09.lean").read_text()
    depth, core, lemmas = re.search(r"Excluded 5 \[4\] := ⟨(\d+),\s*\[(.*?)\],\s*\[(.*?)\],", text, re.S).groups()
    good = [re.findall(r"0x[0-9a-f]+", s) for s in (core, lemmas)]
    rng, changes = random.Random(1), []
    lines = ["import LeafConnectedness.Checker", "open LeafConnectedness", "set_option maxRecDepth 100000"]

    def example(lists, value):
        lines.append(f"example : check 5 [4] {depth} [{', '.join(lists[0])}] [{', '.join(lists[1])}] = {value} := by decide +kernel")

    example(good, "true")
    for _ in range(count):
        new = [good[0][:], good[1][:]]
        which = rng.randrange(2)
        i = rng.randrange(len(new[which]))
        old = new[which][i]
        j = rng.randrange(2, len(old))
        digit = rng.choice([h for h in "0123456789abcdef" if h != old[j]])
        new[which][i] = old[:j] + digit + old[j + 1 :]
        changes.append((which, old, new[which][i]))
        example(new, "false")
    with tempfile.NamedTemporaryFile("w", suffix=".lean") as f:
        f.write("\n".join(lines) + "\n")
        f.flush()
        out = subprocess.run(["lake", "env", "lean", f.name], cwd=LEAN, capture_output=True, text=True).stdout
    accepted = [int(n) - 5 for n in re.findall(r"^\S+\.lean:(\d+):\d+: error: Tactic `decide` proved", out, re.M)]
    if out.count(": error:") != len(accepted) or min(accepted, default=0) < 0:
        raise SystemExit(out[:2000])
    bad = [changes[i] for i in accepted if changes[i][0] or read(int(changes[i][1], 16)) != read(int(changes[i][2], 16))]
    print(f"{count} changed certificates: {count - len(accepted)} rejected, {len(accepted)} accepted")
    print("accepted ones that describe a different clause:", bad or "none")


if __name__ == "__main__":
    main()
