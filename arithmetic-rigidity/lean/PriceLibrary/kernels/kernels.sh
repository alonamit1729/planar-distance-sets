#!/bin/bash
# Checks the theorems of PriceLibrary/Theorems.lean, and the bridges beneath them, in two kernels.
#
# usage, from the folder arithmetic-rigidity/lean, after `lake build PriceLibrary`:
#     bash PriceLibrary/kernels/kernels.sh <output folder>
#
# It exports the theorems with every declaration beneath them (Mathlib, this project, Goel's package,
# Astra's proof of Assertion A and Price's library) into one text file, and gives that file to Lean's
# kernel, which starts from an empty environment (leanchecker --from-export), and to nanoda, a kernel
# written independently in Rust. nanoda refuses any axiom but the three standard ones, and prints the
# statements and the definitions they use as it read them. leanexport, leanchecker and nanoda_bin come
# with Lean 4.37.1 and must be on the PATH. The memory-map limit of Linux may have to be raised first
# (sysctl -w vm.max_map_count=1048576, as root).
#
# Writes to the output folder: cone.ndjson (the export), kernels.txt (the log), statements.txt (what
# nanoda printed) and nanoda-config.json.
set -u
[ $# -eq 1 ] || { echo "usage: $0 <output folder>"; exit 2; }
mkdir -p "$1" || exit 2
OUT=$(cd "$1" && pwd)
MODULE=PriceLibrary.Theorems
P=PriceLibrary
A=ArithmeticRigidity
THEOREMS="$P.theoremC $P.theoremD $P.theoremD_full $P.spectrum $P.corollaryE $P.erdos_fishburn_strong_large_k"
THEOREMS="$THEOREMS $P.price_P2_P3 $P.goelInputA $P.priceB PriceCBridge.prop45 Erdos89.erdos_89"
PRINTED="$P.theoremC $P.theoremD $P.erdos_fishburn_strong_large_k $P.price_P2_P3 $P.goelInputA"
PRINTED="$PRINTED $A.RigidityBelow $A.RigidityBelow' $A.PriceP2 $A.PriceP3 $A.GoelInputA $A.PriceB"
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
