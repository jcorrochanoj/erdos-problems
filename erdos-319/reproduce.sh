#!/usr/bin/env bash
# Verifies every witness behind a(72)..a(107) in exact rational arithmetic, with exhaustive
# minimality checks (all 2^|A| subsets), by three independently written checkers.
# Usage: ./reproduce.sh            (from the erdos-319/ directory)
set -u
cd "$(dirname "$0")"
B=build; mkdir -p "$B"
fail=0
step() { echo; echo "== $*"; }

step "Compiling rev_mitm (brute force over all 2^|A| subsets, no pruning)"
g++ -O2 -o "$B/rev_mitm" verification/rev_mitm.cpp || { echo "compile failed"; exit 1; }

step "Checker 1: src/verificar.py (exact Fraction sum + exhaustive DP subset count)"
if python3 src/verificar.py "$B/verificar.log" results/witnesses/*.json > "$B/verificar.out" 2>&1; then
  grep -c "PRIMITIVA" "$B/verificar.out" | sed 's/^/  witnesses OK: /'
else
  cat "$B/verificar.out"; echo "  verificar.py FAILED"; fail=1
fi
grep -q FALLO "$B/verificar.out" && fail=1

step "Checker 2: verification/rev_testigos.py (exact count by prime elimination + rev_mitm brute force, against a_72_107.csv)"
if python3 verification/rev_testigos.py "$B/rev_mitm"; then :; else echo "  rev_testigos.py FAILED"; fail=1; fi

step "Checker 3: verification/verif_105.py (independent check of the 56-term witness for N = 105)"
python3 verification/verif_105.py results/witnesses/N_105.json || fail=1

step "Table results/a_72_107.csv"
column -s, -t < results/a_72_107.csv 2>/dev/null || cat results/a_72_107.csv

echo
if [ "$fail" -eq 0 ]; then echo "RESULT: all witnesses verified, 0 errors."; else echo "RESULT: ERRORS found (see above)."; fi

cat <<'MSG'

Further checks (not run by this script):

  Optimality upper bounds, reviewer program (all denominators 1..N, no active-set or dominance pruning):
    g++ -O3 -march=native -pthread -o build/rev_opt verification/rev_opt.cpp
    ./build/rev_opt 0 4 1000 74:40 75:43 79:46 84:47 87:49 89:50 90:51 95:52 98:54 101:55 104:56 107:57
    (arguments: default K, threads, seconds per question, then N or N:K; expect INFEASIBLE for every pair)

  Optimality upper bounds, search program bloques.cpp (denominators passed explicitly; 1..N is the safe choice):
    g++ -O3 -march=native -fopenmp -pthread -o build/bloques src/bloques.cpp
    ./build/bloques 2520 40 8 600 $(seq 1 74)
    ./build/bloques 2520 57 8 1200 $(seq 1 107)

  Optimality upper bounds, second program probador3.cpp:
    g++ -O3 -march=native -pthread -o build/probador3 src/probador3.cpp
    ./build/probador3 74 40 2520 8 600

  Search driver conductor.py (needs numpy; compiles nothing by itself):
    g++ -O3 -march=native -shared -fPIC -o src/libsep.so src/sep.cpp
    g++ -O3 -march=native -fopenmp -pthread -o src/bloques src/bloques.cpp
    (cd src && python3 conductor.py 72 91 2520 8 600 salida.log ../build/testigos_conductor)

  Lean 4 (arithmetic core of the block lemma only), from a Mathlib project:
    lake env lean /path/to/erdos-319/lean/Erdos319Bloques.lean
    (expect: 'erdos319_bloque' depends on axioms: [propext, Classical.choice, Quot.sound])
MSG
exit $fail
