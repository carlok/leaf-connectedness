#!/bin/sh
# usage: cegar.sh N JOBS TIMEOUT   run every skeleton shape of order N not yet decided
set -eu
cd "$(dirname "$0")"
N=$1 J=$2 T=$3; D=runs/final/$N; mkdir -p "$D"; touch "$D/summary.txt"
python3 checks/shapes.py "$N" | while read -r s; do grep -q "^shape=$s " "$D/summary.txt" || echo "$s"; done |
  xargs -P "$J" -I{} sh -c "timeout $T target/release/cegar {} $D 2>/dev/null >> $D/summary.txt || true"
echo "n=$N shapes=$(python3 checks/shapes.py "$N" | wc -l | tr -d ' ') unsat=$(grep -c 'UNSAT$' "$D/summary.txt") found=$(grep -c FOUND "$D/summary.txt" || true)"
awk '{print $1,$3,$(NF-2)}' "$D/summary.txt" | sort -t= -k4 -n | tail -${4:-4}
