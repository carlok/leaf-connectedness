#!/bin/sh
# usage: certify.sh N JOBS   re-check every shape of order N; log to runs/final/N/certified.txt
set -eu
cd "$(dirname "$0")"
N=$1 J=$2; D=runs/final/$N; touch "$D/certified.txt"
# slowest searches first; split once for each doubling beyond 6000 s of search
left=$(python3 checks/shapes.py "$N" | while read -r s; do
  grep -q "^shape=$s .*VERIFIED$" "$D/certified.txt" || echo "$(sed -n "s/^shape=$s .* time=\([0-9.]*\)s.*/\1/p" "$D/summary.txt") $s"
done | sort -rn | awk '{d = 0; for (t = $1; t > 6000; t /= 2) d++; print $2 ":" d}')
[ -z "$left" ] || .venv/bin/python checks/certify.py --jobs "$J" "$D" $left >> "$D/certified.txt"
echo "n=$N shapes=$(python3 checks/shapes.py "$N" | wc -l | tr -d ' ') verified=$(grep -c 'VERIFIED$' "$D/certified.txt")"
