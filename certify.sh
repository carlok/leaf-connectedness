#!/bin/sh
# usage: certify.sh N JOBS   re-check every shape of order N; log to runs/final/N/certified.txt
set -eu
cd "$(dirname "$0")"
N=$1 J=$2; D=runs/final/$N; touch "$D/certified.txt"
python3 checks/shapes.py "$N" | while read -r s; do grep -q "^shape=$s .*VERIFIED$" "$D/certified.txt" || echo "$s"; done |
  xargs -P "$J" -I{} sh -c ".venv/bin/python checks/certify.py $D {} >> $D/certified.txt"
echo "n=$N shapes=$(python3 checks/shapes.py "$N" | wc -l | tr -d ' ') verified=$(grep -c 'VERIFIED$' "$D/certified.txt")"
