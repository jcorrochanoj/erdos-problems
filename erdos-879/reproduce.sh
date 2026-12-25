#!/usr/bin/env bash
# Rebuilds and checks everything. Exit code 0 only if every step passes.
# Needs: g++ (C++17), python3 (standard library only), and Lean through elan. About 1 GB of RAM.
# Optional: MATHLIB_DIR=/path/to/built/mathlib4 also compiles the bridge in puente/.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
rm -rf build && mkdir -p build/neg build/lean
N=200000

echo "== 1. compile"
for f in gen verify tail; do g++ -O2 -std=c++17 -Wall -pthread -o build/$f src/$f.cpp; done

echo "== 2. the shipped certificates are what the generator writes"
./build/gen interval $N > build/intervals.cert
./build/gen exact 5000 > build/exact.cert
cmp build/intervals.cert certs/intervals.cert
cmp build/exact.cert certs/exact.cert

echo "== 3. both verifiers on all certificates"
pids=()
./build/verify certs/intervals.cert 1 $N & pids+=($!)
./build/verify certs/exact.cert 1 5000 exact build/G_cpp.txt & pids+=($!)
for p in "${pids[@]}"; do wait "$p"; done
python3 src/verify.py certs/intervals.cert 1 $N
python3 src/verify.py certs/exact.cert 1 5000 exact build/G_py.txt

echo "== 4. sanity checks"
python3 src/sanity.py build/G_cpp.txt build/G_py.txt certs/b186736.txt certs/exact.cert \
    certs/intervals.cert ./build/verify src/verify.py build/neg

echo "== 5. tail n > $N (not part of the Lean proof)"
./build/tail
python3 src/tail.py

echo "== 6. Lean"
python3 src/lean_data.py certs/intervals.cert build/lean 24
diff -r build/lean/Erdos879Small/Data lean/Erdos879Small/Data
cmp build/lean/Erdos879Small/Main.lean lean/Erdos879Small/Main.lean
cmp build/lean/Erdos879Small/Primes.lean lean/Erdos879Small/Primes.lean
if grep -rnE '\b(sorry|admit|axiom|native_decide)\b' lean/Erdos879Small lean/Erdos879Small.lean puente/Puente; then
    echo "forbidden word in the Lean sources"; exit 1
fi
(cd lean && lake build && lake env lean Check.lean) | tee build/lean.log
# exactly two reports, each with standard axioms only
python3 - build/lean.log 2 <<'EOF'
import re, sys
t = open(sys.argv[1]).read()
rep = re.findall(r"depends on axioms: \[([^\]]*)\]", t)
none = t.count("does not depend on any axioms")
ok = {"propext", "Classical.choice", "Quot.sound"}
bad = {a.strip() for r in rep for a in r.split(",")} - ok
if bad or len(rep) + none != int(sys.argv[2]):
    sys.exit("axiom check failed: %s" % (bad or "wrong number of reports"))
print("axioms: only", ", ".join(sorted({a.strip() for r in rep for a in r.split(",")})))
EOF

if [ -n "${MATHLIB_DIR:-}" ]; then
    echo "== 7. bridge (Mathlib)"
    bash puente/check.sh
    if grep -E 'sorryAx|ofReduceBool|trustCompiler' puente/build/axioms.txt; then exit 1; fi
    [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' puente/build/axioms.txt)" = 2 ]
else
    echo "== 7. bridge (Mathlib): SKIPPED, MATHLIB_DIR is not set"
    echo "ALL CHECKS PASSED, EXCEPT THE BRIDGE (NOT RUN)"
    exit 0
fi
echo "ALL CHECKS PASSED"
