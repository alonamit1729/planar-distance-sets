#!/bin/bash
# Checks price_P1 and the three theorems of ArithmeticRigidity/AssertionA.lean in two kernels.
#
# usage, from the folder arithmetic-rigidity/lean, after `lake build`:
#     bash ../assertion-a/checks/kernels.sh <output folder>
#
# It exports the four theorems with every declaration beneath them, Mathlib's included, into one text file
# (about 850 MB), and gives that file to Lean's kernel, which starts from an empty environment
# (leanchecker --from-export), and to nanoda, a kernel written independently in Rust. nanoda refuses any
# axiom but the three standard ones, and prints the statements and the definitions they use as it read them.
# About 6 minutes. leanexport, leanchecker and nanoda_bin come with Lean 4.37.1 and must be on the PATH.
#
# Writes to the output folder: cone.ndjson (the export), kernels.txt (the log), statements.txt (what nanoda
# printed) and nanoda-config.json.
set -u
[ $# -eq 1 ] || { echo "usage: $0 <output folder>"; exit 2; }
mkdir -p "$1" || exit 2
OUT=$(cd "$1" && pwd)
MODULE=ArithmeticRigidity.Price
P=ArithmeticRigidity
THEOREMS="$P.price_P1 $P.AssertionA.as_printed $P.AssertionA.nine_twentieths $P.AssertionA.every_constant"
PRINTED="$THEOREMS $P.PriceP1 $P.FewDistances $P.D $P.distSet $P.ConjStable $P.Wof $P.Lof"
LEAN_PATH=$(lake env printenv LEAN_PATH) || exit 1
export LEAN_PATH
cd "$OUT" || exit 2
{
  echo "module   $MODULE"
  echo "theorems $THEOREMS"
  leanexport $MODULE -- $THEOREMS > cone.ndjson
  echo "leanexport: exit code $?, $(stat -c %s cone.ndjson) bytes, sha256 $(sha256sum cone.ndjson | cut -d' ' -f1)"
  echo "leanchecker --from-export:"
  leanchecker --from-export cone.ndjson
  echo "exit code $?"
  {
    echo '{ "export_file_path": "cone.ndjson", "use_stdin": false,'
    echo '  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,'
    echo '  "nat_extension": true, "string_extension": true,'
    echo "  \"pp_declars\": [\"$(echo $PRINTED | sed 's/ /", "/g')\"],"
    echo '  "pp_options": { "all": false, "explicit": false, "universes": false, "notation": true, "proofs": false,'
    echo '                  "indent": 2, "width": 100 },'
    echo '  "pp_to_stdout": false, "pp_output_path": "statements.txt", "print_success_message": true }'
  } > nanoda-config.json
  : > statements.txt
  echo "nanoda:"
  nanoda_bin nanoda-config.json
  echo "exit code $?"
} 2>&1 | tee kernels.txt
