#!/usr/bin/env bash
# Reproduce and cross-check the computations of this package.
#
#   ./reproduce.sh          quick mode (a few minutes, < 3 GiB RAM):
#                           build, edge cases, A and B up to x = 10^8, all published-data
#                           checks, sum-of-phi checksums, and agreement with the stored
#                           full results in results/.
#   ./reproduce.sh --full   additionally recomputes A up to x = 10^10 (sieve to 6.33e10;
#                           ~25 min on 7-8 cores, ~0.7 GiB) and B up to 10^9 (~8 GiB,
#                           single thread), and re-runs every check on those outputs.
# V'(10^11) (stored in results/a_vprime_1e11.csv, ~30 min on 7 cores, 6.1 GiB) is recomputed with:
#   ./bin/totient_sieve 100000000000 --nmax 100000000000 --threads 7 --out work/a_vprime_1e11.csv
#
# Threads: --threads N or environment THREADS (default 8). Requires g++ with OpenMP and python3.
# Exit status 0 iff every check passes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
THREADS="${THREADS:-8}"
FULL=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --full) FULL=1 ;;
    --threads) THREADS="$2"; shift ;;
    *) echo "usage: $0 [--full] [--threads N]" >&2; exit 2 ;;
  esac
  shift
done
work="$here/work"
mkdir -p "$work"

bash ./build.sh

echo "== edge cases (x = 1, 2, 3, 4, 10, 100) =="
./bin/totient_sieve 100 --threads 1 --out "$work/a_100.csv" 2> "$work/a_100.log"
./bin/minpre_linear 1000 100 "$work/b_100.csv" 2> "$work/b_100.log"
python3 - "$work/a_100.csv" "$work/b_100.csv" <<'EOF'
import csv, sys
# hand-checkable: phi(1..12) = 1,1,2,2,4,2,6,4,6,4,10,4
want = {1: (1, 1), 2: (1, 2), 3: (2, 2), 4: (2, 3), 10: (4, 6), 100: (34, 38)}  # x: (V', V)
for path in sys.argv[1:]:
    rows = {int(r["x"]): r for r in csv.DictReader(open(path))}
    for x, (vp, v) in want.items():
        got = (int(rows[x]["Vprime"]), int(rows[x]["V"]))
        assert got == (vp, v), (path, x, got, (vp, v))
print("edge cases OK")
EOF

echo "== A (segmented sieve) and B (linear sieve + least preimage) up to x = 10^8 =="
./bin/totient_sieve 100000000 --threads "$THREADS" --out "$work/a_1e8.csv" 2> "$work/a_1e8.log"
./bin/minpre_linear 611291051 100000000 "$work/b_1e8.csv" "$work/b_dense.csv" 2> "$work/b_1e8.log"
python3 src/compare.py --oeis oeis --phisum bin/phisum \
  --a "$work/a_1e8.csv" "$work/a_1e8.log" --b "$work/b_1e8.csv" "$work/b_1e8.log" \
  --dense "$work/b_dense.csv" --json "$work/verification_quick.json"

echo "== stored full results agree with the fresh quick run on the overlap =="
python3 - "$work/a_1e8.csv" results/a_1e10.csv results/a_vprime_1e11.csv results/b_1e9.csv <<'EOF'
import csv, sys
fresh = {int(r["x"]): r for r in csv.DictReader(open(sys.argv[1]))}
for path in sys.argv[2:]:
    stored = {int(r["x"]): r for r in csv.DictReader(open(path))}
    common = sorted(set(fresh) & set(stored))
    for x in common:
        assert fresh[x]["Vprime"] == stored[x]["Vprime"], (path, x)
        if fresh[x]["V_valid"] == "1" and stored[x]["V_valid"] == "1":
            assert fresh[x]["V"] == stored[x]["V"], (path, x)
    print(f"{path}: {len(common)} common rows agree")
EOF

echo "== stored full results: all checks (published data, A vs B, checksums) =="
python3 src/compare.py --oeis oeis --phisum bin/phisum \
  --a results/a_1e10.csv logs/a_1e10.log --a results/a_vprime_1e11.csv logs/a_vprime_1e11.log \
  --b results/b_1e8.csv logs/b_1e8.log --b results/b_1e9.csv logs/b_1e9.log \
  --dense results/b_dense_1_10000.csv --json "$work/verification_stored.json"

if [[ $FULL == 1 ]]; then
  echo "== FULL: A up to 10^10, B up to 10^9 =="
  ./bin/totient_sieve 10000000000 --threads "$THREADS" --out "$work/a_1e10.csv" 2> "$work/a_1e10.log"
  ./bin/minpre_linear 1000000000 1000000000 "$work/b_1e9.csv" 2> "$work/b_1e9.log"
  python3 src/compare.py --oeis oeis --phisum bin/phisum \
    --a "$work/a_1e10.csv" "$work/a_1e10.log" --b "$work/b_1e8.csv" "$work/b_1e8.log" \
    --b "$work/b_1e9.csv" "$work/b_1e9.log" --json "$work/verification_full.json"
  cmp "$work/a_1e10.csv" results/a_1e10.csv
  cmp "$work/b_1e9.csv" results/b_1e9.csv
  echo "full recomputation identical to stored results"
fi
echo "ALL CHECKS PASSED"
