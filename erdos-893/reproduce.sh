#!/usr/bin/env bash
# Reproduce the Lean check and the numerical check.
# MATHLIB_DIR must point to a built mathlib4 checkout with the toolchain in lean/lean-toolchain
# (Lean v4.38.0-rc2, mathlib4 commit 5159a472ee098f02aac7e2a09a2849a51a57ecff).
# The file is compiled with `lake env lean` from that checkout, so the already-built Mathlib
# oleans are reused and nothing is downloaded.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB_DIR:?set MATHLIB_DIR to a built mathlib4 checkout}"
cd "$MATHLIB_DIR" || exit 1
echo "== Lean version"
lake env lean --version
echo "== Lean check: lake env lean lean/Erdos893Uniform.lean (includes #print axioms)"
lake env lean "$HERE/lean/Erdos893Uniform.lean" > "$HERE/lean_check.out" 2>&1
rc=$?
cat "$HERE/lean_check.out"
if [ $rc -ne 0 ] || grep -Eq 'sorry|error' "$HERE/lean_check.out"; then echo "LEAN CHECK FAILED"; exit 1; fi
echo "== Axiom check (only propext, Classical.choice, Quot.sound allowed)"
# Every '#print axioms' command must have produced a result line.
n_cmds=$(grep -Ec '^[[:space:]]*#print axioms' "$HERE/lean/Erdos893Uniform.lean")
n_lines=$(grep -Ec "depends on axioms:|does not depend on any axioms" "$HERE/lean_check.out")
if [ "$n_cmds" -eq 0 ] || [ "$n_lines" -lt "$n_cmds" ]; then
  echo "AXIOM CHECK FAILED: expected $n_cmds '#print axioms' results, found $n_lines"; exit 1
fi
if grep -q 'sorryAx' "$HERE/lean_check.out"; then echo "AXIOM CHECK FAILED: sorryAx present"; exit 1; fi
bad=$(grep -o 'depends on axioms: \[[^]]*\]' "$HERE/lean_check.out" \
  | sed -E 's/^depends on axioms: \[//; s/\]$//' | tr ',' '\n' \
  | sed -E 's/^[[:space:]]+//; s/[[:space:]]+$//' | grep -v '^$' \
  | grep -Ev '^(propext|Classical\.choice|Quot\.sound)$' || true)
if [ -n "$bad" ]; then echo "AXIOM CHECK FAILED: unexpected axioms:"; echo "$bad"; exit 1; fi
echo "AXIOM CHECK OK ($n_lines results)"
echo "== Python check (KMAX=120)"
cd "$HERE/verify"
python3 verify_893.py 120 2>&1 | tee "$HERE/python_check.out"
exit ${PIPESTATUS[0]}
