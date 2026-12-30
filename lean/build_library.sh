#!/bin/bash
# Build the two Lean libraries that the verdict code needs: Lean 4 v4.35.0 (lean-toolchain) and a Mathlib built for it (the copy used in
# the study had the dependency revisions listed in mathlib-lake-manifest.json).
# The verdict code (code/prove6.py, code/prove_wrong.py) expects these fixed paths, as in the study:
#   /opt/study/leanprover--lean4---v4.35.0/bin/lean and .../bin/leanchecker
#   /opt/study/packages/{mathlib,batteries,aesop,Qq,proofwidgets,plausible,LeanSearchClient,importGraph,Cli}/.lake/build/lib/lean
# Output: the version-5 library (theorems "program = network") in $PR_LIB5 (default /opt/study/work/lib5), and the wrong-prover library
# (theorems "program is wrong") in $PR_WROOT/lib (default /opt/study/wrong/lib), with the version-5 files linked into it, because Lean takes
# the first PR folder on its search path. bash build_library.sh
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
L=${LEAN:-/opt/study/leanprover--lean4---v4.35.0/bin/lean}; PK=${PACKAGES:-/opt/study/packages}
LIB5=${PR_LIB5:-/opt/study/work/lib5}; WROOT=${PR_WROOT:-/opt/study/wrong}
PKP=$(for p in mathlib batteries aesop Qq proofwidgets plausible LeanSearchClient importGraph Cli; do printf "%s:" "$PK/$p/.lake/build/lib/lean"; done)
mkdir -p "$LIB5/PR" "$WROOT/lib/PR"
cd "$HERE"
for m in Engine Sem Val Layer NetSound Expr Claim Measure Strip Tree Prog Gen; do
  echo "== PR.$m"; LEAN_PATH="$LIB5:$PKP" "$L" -o "$LIB5/PR/$m.olean" "PR/$m.lean"
done
for f in "$LIB5"/PR/*.olean; do ln -sf "$f" "$WROOT/lib/PR/"; done
echo "== PR.Wrong"; LEAN_PATH="$WROOT/lib:$PKP" "$L" -o "$WROOT/lib/PR/Wrong.olean" PR/Wrong.lean
echo "== axioms of the wrong-prover's theorems (expected: propext, Classical.choice, Quot.sound only)"
LEAN_PATH="$WROOT/lib:$PKP" "$L" AxiomsWrong.lean
echo "built: $LIB5/PR and $WROOT/lib/PR"
