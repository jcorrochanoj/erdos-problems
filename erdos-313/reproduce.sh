#!/usr/bin/env bash
# Reproduce the Lean 4 kernel check (including strict axiom audit) and independent Python check.
# MATHLIB_DIR must point to a built mathlib4 checkout matching lean/lean-toolchain
# (Lean v4.38.0-rc2, mathlib4 commit 5159a472ee098f02aac7e2a09a2849a51a57ecff).
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB_DIR:?set MATHLIB_DIR to a built mathlib4 checkout}"

echo "== Source hygiene check (no sorry / sorryAx / admit / native_decide / +native / trustEvalAsAxioms / axiom)"
python3 - "$HERE/lean/Erdos313Structure.lean" <<'PY'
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
bad = re.findall(r"(?:\b(?:sorry|sorryAx|admit|native_decide|trustEvalAsAxioms|axiom)\b|\+native\b)", code)
if bad:
    print(f"SOURCE HYGIENE CHECK FAILED: forbidden tokens in code: {bad}")
    sys.exit(1)
print("SOURCE HYGIENE CHECK PASSED (0 sorry, 0 sorryAx, 0 admit, 0 native_decide/+native, 0 trustEvalAsAxioms, 0 custom axiom)")
PY
if [ $? -ne 0 ]; then
  exit 1
fi

cd "$MATHLIB_DIR" || exit 1
echo "== Lean & Mathlib pin check"
LEAN_VER="$(lake env lean --version)"
echo "$LEAN_VER"
if ! echo "$LEAN_VER" | grep -q "4.38.0-rc2"; then
  echo "TOOLCHAIN CHECK FAILED: expected Lean 4.38.0-rc2"
  exit 1
fi
if [ -d "$MATHLIB_DIR/.git" ]; then
  ML_REV="$(git -C "$MATHLIB_DIR" rev-parse HEAD)"
  echo "mathlib4 commit: $ML_REV"
  if [ "$ML_REV" != "5159a472ee098f02aac7e2a09a2849a51a57ecff" ]; then
    echo "MATHLIB PIN CHECK FAILED: expected 5159a472ee098f02aac7e2a09a2849a51a57ecff, got $ML_REV"
    exit 1
  fi
fi

echo "== Lean check: lake env lean lean/Erdos313Structure.lean (includes #print axioms)"
lake env lean "$HERE/lean/Erdos313Structure.lean" > "$HERE/lean_check.out" 2>&1
rc=$?
cat "$HERE/lean_check.out"
if [ $rc -ne 0 ]; then
  echo "LEAN CHECK FAILED (exit $rc)"
  exit 1
fi

echo "== Strict full-coverage axiom & warning audit"
python3 - "$HERE/lean/Erdos313Structure.lean" "$HERE/lean_check.out" <<'PY'
import re, sys
src = open(sys.argv[1]).read()
text = open(sys.argv[2]).read()

# Strip comments from source to extract all public theorem/lemma names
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
public_decls = set(re.findall(r"(?m)^(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", code))
if len(public_decls) < 26:
    print(f"AXIOM AUDIT FAILED: expected >= 26 public theorems/lemmas, found {len(public_decls)}")
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", text, flags=re.S)
audited = {}
for name, body in matches:
    short = name.split(".")[-1]
    axs = {a.strip() for a in body.split(",") if a.strip()}
    extra = axs - allowed
    if extra:
        print(f"AXIOM AUDIT FAILED: disallowed axioms {extra} in {name}")
        sys.exit(1)
    audited[short] = axs

missing = sorted(public_decls - set(audited.keys()))
if missing:
    print(f"AXIOM AUDIT FAILED: public declarations missing from #print axioms: {missing}")
    sys.exit(1)

if re.search(r"\bsorryAx\b|\b(?:error|warning):|declaration uses 'sorry'", text):
    print("AXIOM AUDIT FAILED: found sorryAx, error, or warning in Lean output")
    sys.exit(1)
print(f"AXIOM AUDIT PASSED ({len(audited)}/{len(public_decls)} public theorems audited, 0 warnings/errors, only standard axioms {sorted(allowed)})")
PY
if [ $? -ne 0 ]; then
  exit 1
fi

echo "== Independent Python verification"
python3 "$HERE/verify/verify_313.py" 2>&1 | tee "$HERE/python_check.out"
exit ${PIPESTATUS[0]}
