#!/usr/bin/env bash
# Reproduce the Lean 4 kernel check (including strict axiom audit) and independent Python check.
# MATHLIB_DIR must point to a built mathlib4 checkout matching lean/lean-toolchain
# (Lean v4.38.0-rc2, mathlib4 commit 5159a472ee098f02aac7e2a09a2849a51a57ecff).
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB_DIR:?set MATHLIB_DIR to a built mathlib4 checkout}"

echo "== Source hygiene check (no sorry / sorryAx / admit / native_decide / axiom in code)"
python3 - "$HERE/lean/Erdos1059Bounds.lean" <<'PY'
import re, sys
src = open(sys.argv[1]).read()
out, i, depth, n = [], 0, 0, len(src)
while i < n:
    if src[i:i+2] == "/-":
        depth += 1; i += 2
    elif src[i:i+2] == "-/" and depth > 0:
        depth -= 1; i += 2
    elif depth == 0 and src[i:i+2] == "--":
        j = src.find("\n", i)
        i = n if j < 0 else j
    elif depth == 0:
        out.append(src[i]); i += 1
    else:
        i += 1
code = "".join(out)
bad = re.findall(r"\b(sorry|sorryAx|admit|native_decide|axiom)\b", code)
if bad:
    print(f"SOURCE HYGIENE CHECK FAILED: forbidden tokens in code: {bad}")
    sys.exit(1)
print("SOURCE HYGIENE CHECK PASSED (0 sorry, 0 sorryAx, 0 admit, 0 native_decide, 0 custom axiom)")
PY
if [ $? -ne 0 ]; then
  exit 1
fi

cd "$MATHLIB_DIR" || exit 1
echo "== Lean version"
lake env lean --version

echo "== Lean check: lake env lean lean/Erdos1059Bounds.lean (includes #print axioms)"
lake env lean "$HERE/lean/Erdos1059Bounds.lean" > "$HERE/lean_check.out" 2>&1
rc=$?
cat "$HERE/lean_check.out"
if [ $rc -ne 0 ]; then
  echo "LEAN CHECK FAILED (exit $rc)"
  exit 1
fi

echo "== Strict axiom & warning audit"
python3 - "$HERE/lean_check.out" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l.strip() for l in text.splitlines() if "depends on axioms:" in l]
if len(lines) < 14:
    print(f"AXIOM AUDIT FAILED: expected >= 14 #print axioms lines, got {len(lines)}")
    sys.exit(1)
for l in lines:
    m = re.search(r"depends on axioms: \[(.*)\]", l)
    if not m:
        print(f"AXIOM AUDIT FAILED: unparsed line: {l}")
        sys.exit(1)
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = axs - allowed
    if extra:
        print(f"AXIOM AUDIT FAILED: disallowed axioms {extra} in: {l}")
        sys.exit(1)
if re.search(r"\bsorryAx\b|\b(?:error|warning):|declaration uses 'sorry'", text):
    print("AXIOM AUDIT FAILED: found sorryAx, error, or warning in Lean output")
    sys.exit(1)
print(f"AXIOM AUDIT PASSED ({len(lines)} theorems, 0 warnings/errors, only standard axioms {sorted(allowed)})")
PY
if [ $? -ne 0 ]; then
  exit 1
fi

echo "== Independent Python numerical verification (LIMIT=1000000)"
python3 "$HERE/verify/verify_1059.py" 1000000 2>&1 | tee "$HERE/python_check.out"
exit ${PIPESTATUS[0]}
