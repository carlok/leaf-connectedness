#!/bin/sh
# Prints the axioms of the main theorems (Audit.lean) and fails if one is not standard. With the argument "nanoda" it also
# exports the theorems, with everything they depend on, and has them checked by nanoda, a type checker that is independent
# of Lean's kernel. Run it in this folder, after `lake build`. The checker and the exporter come with the Lean toolchain.
set -e
D=.lake/check
B=$(lake env lean --print-prefix)/bin
mkdir -p $D
NAMES=$(sed -n 's/^#print axioms //p' Audit.lean)
N=$(echo "$NAMES" | wc -l | tr -d ' ')
lake env lean Audit.lean > $D/axioms.txt
M=$(grep -c "depends on axioms" $D/axioms.txt || true)
[ "$M" = "$N" ] || { echo "expected $N answers from Lean, got $M"; exit 1; }
BAD=$(tr '\n' ' ' < $D/axioms.txt | sed "s/'[^']*' depends on axioms: \[//g" | tr '],' '\n\n' | sed 's/ //g' | sort -u |
  grep -v '^$' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
echo "$N theorems; axioms other than the three standard ones: ${BAD:-none}"
[ -z "$BAD" ]
[ "$1" = nanoda ] || exit 0
lake env "$B/leanexport" LeafConnectedness -- $NAMES > $D/export
cat > $D/config.json <<J
{"export_file_path": "$D/export", "use_stdin": false, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "num_threads": 2, "nat_extension": true, "string_extension": true,
 "pp_declars": ["LeafConnectedness.smallest_order"], "pp_to_stdout": true, "print_success_message": true}
J
"$B/nanoda_bin" $D/config.json
rm $D/export
