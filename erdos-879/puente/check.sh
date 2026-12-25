#!/usr/bin/env bash
# Compiles the Mathlib bridge against an existing, already built Mathlib checkout (read-only use).
#   MATHLIB_DIR=/path/to/mathlib4 puente/check.sh
# Needs ../lean built first, and the same Lean toolchain for both (leanprover/lean4:v4.38.0-rc2).
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_DIR:?set MATHLIB_DIR to a built Mathlib checkout}"
cmp -s "$MATHLIB_DIR/lean-toolchain" ../lean/lean-toolchain || { echo "toolchain mismatch"; exit 1; }
P="$PWD/build:$PWD/../lean/.lake/build/lib/lean:$MATHLIB_DIR/.lake/build/lib/lean"
for d in "$MATHLIB_DIR"/.lake/packages/*/; do P="$P:${d}.lake/build/lib/lean"; done
mkdir -p build/Puente
cp ../lean/lean-toolchain .
export LEAN_PATH="$P"
lean -o build/Puente/StructOfSupply.olean Puente/StructOfSupply.lean
lean -o build/Puente/Main.olean Puente/Main.lean | tee build/axioms.txt
