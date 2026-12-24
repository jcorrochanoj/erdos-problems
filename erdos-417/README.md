# Erdős Problem #417: exact values of V(x) up to 10^10 and V'(x) up to 10^11

This package computes exactly the two totient-counting functions of
[Erdős Problem #417](https://www.erdosproblems.com/417):

- **V'(x)** = #{ φ(m) : 1 ≤ m ≤ x } (distinct totient values of the first x integers; OEIS A061070),
- **V(x)** = #{ v ≤ x : v = φ(m) for some m ≥ 1 } (totients up to x; OEIS A264810, and V(10^n) = OEIS A221283),

together with the gap **E(x) = V(x) − V'(x)**: the number of totients v ≤ x whose least preimage is > x.
The problem asks whether lim V(x)/V'(x) exists, and whether it is > 1.

**This is numerical evidence only. It does not decide whether the limit exists, nor its value.**

Convention: φ(1) = 1 is counted, so V(1) = V'(1) = 1. "≤" is used throughout.

## Results

All numbers below except those marked * were computed exactly (integer arithmetic, exhaustive search made
complete by the capture bound below). "Published" means the value already appeared in the literature or in OEIS and is
reproduced here. "New" only means we did not find it published, not that nobody has computed it: OEIS has no sequence for
V'(10^n), and the Problem-a-Day working report (28 July 2026) stops at x = 10^7.

| x | V'(x) | V(x) | E = V − V' | V/V' | status |
|---:|---:|---:|---:|---:|---|
| 1 | 1 | 1 | 0 | 1.000000000 | published |
| 2 | 1 | 2 | 1 | 2.000000000 | published |
| 3 | 2 | 2 | 0 | 1.000000000 | published |
| 10 | 4 | 6 | 2 | 1.500000000 | published |
| 10^2 | 34 | 38 | 4 | 1.117647059 | published |
| 10^3 | 264 | 291 | 27 | 1.102272727 | published |
| 10^4 | 2160 | 2374 | 214 | 1.099074074 | published |
| 10^5 | 18412 | 20254 | 1842 | 1.100043450 | published |
| 10^6 | 163861 | 180184 | 16323 | 1.099614918 | published |
| 5·10^6 | 763727 | 840178 | 76451 | 1.100102524 | published |
| 10^7 | 1485793 | 1634372 | 148579 | 1.099999798 | published |
| 2·10^7 | 2893424 | 3183543 | 290119 | 1.100268402 | new |
| 5·10^7 | 6996848 | 7699989 | 703141 | 1.100493965 | new |
| 10^8 | **13663779** | 15037909 | 1374130 | 1.100567347 | V' new, V = A221283 |
| 2·10^8 | 26705458 | 29395153 | 2689695 | 1.100717052 | new |
| 5·10^8 | 64854191 | 71399658 | 6545467 | 1.100925891 | V' new, V = Ford (Table 1) |
| 10^9 | **127008756** | 139847905 | 12839149 | 1.101088692 | V' new, V = A221283 |
| 2·10^9 | 248923624 | 274107751 | 25184127 | 1.101172105 | new |
| 5·10^9 | 606480512 | 667935656 | 61455144 | 1.101330781 | new |
| 10^10 | **1190430236** | 1311179363 | 120749127 | 1.101433182 | V' new, V = A221283 |
| 2·10^10 | 2337993382 | — | — | — | V' new (V not computed) |
| 5·10^10 | 5711053477 | — | — | — | V' new (V not computed) |
| 10^11 | **11230263028** | 12372781988* | 1142518960* | 1.101735726* | V' new; *V taken from A221283, not recomputed here |

More rows (every x ≤ 10^4, and 10^k, 2·10^k, 5·10^k): `results/a_1e10.csv`; the table above is
`results/table.csv`. The rows above 10^10 come from a V'-only run (see *x = 10^11* below).

Observation (not a claim): from 10^7 to 10^11 the ratio V/V' increases slowly and monotonically at the
sampled powers of ten (1.09999980, 1.10056735, 1.10108869, 1.10143318, 1.10173573), and E/V goes from
0.09091 to 0.09234. Below 10^7 the ratio is not monotone (1.10004345 at 10^5, 1.09961492 at 10^6), and nothing
is claimed about x between the sampled points. Such a slow drift is
compatible both with convergence and with non-convergence; finite data cannot settle either.

## Method

### Capture bound (why a finite sieve gives the exact V(x))

Let p_1 < p_2 < ... be the primes, K(x) = max{k : ∏_{i≤k}(p_i − 1) ≤ x} and
R(x) = ∏_{i≤K(x)} p_i/(p_i − 1). If φ(n) ≤ x then n ≤ x·R(x).
(Sketch: if n has ω distinct prime factors then φ(n) ≥ ∏_{i≤ω}(p_i − 1), so ω ≤ K(x); and
n/φ(n) = ∏_{p|n} p/(p−1) ≤ ∏_{i≤ω} p_i/(p_i−1) ≤ R(x).) This is §4 of the Problem-a-Day report.
So V(x) is obtained by sieving φ(n) for all n ≤ N(x) = ⌊x·R(x)⌋, and V'(x) needs only n ≤ x.
Bounds used: N(10^8) = 611 291 051, N(10^9) = 6 112 910 517, N(10^10) = 63 312 287 507.

### Implementation A — `src/totient_sieve.cpp` (all values up to 10^10)

Segmented sieve of φ over n = 1..N, parallel over 2^20-long blocks (OpenMP). Each block keeps φ and the
unfactored part of n; dividing out a prime p is an exact division, done by multiplying by p^{-1} mod 2^64,
and the last prime factor above √n also uses an exact modular inverse. The attained values go into an atomic
bitset that only holds 1 and the even numbers (φ(n) is even for n ≥ 3; an odd value > 1 would be
reported as an error). Phase 1 runs n = 1..x and stops at every checkpoint c to take
V'(c) = popcount(values ≤ c); this is exact because φ(n) ≤ n. Phase 2 runs n = x+1..N(x) and marks
only values ≤ x; at the end V(c) is the popcount of the values ≤ c, for every c with N(c) ≤ N(x).

### Implementation B — `src/minpre_linear.cpp` (up to 10^8 for V, 10^9 for V')

Single-threaded linear (Euler) sieve of φ with the recurrence φ(pi) = φ(i)·p or φ(i)·(p−1), followed by
the least-preimage array M(v) = min{n ≤ L : φ(n) = v} over all v ≤ X. Then
V'(c) = #{v : M(v) ≤ c} and V(c) = #{v ≤ c : M(v) exists}, both counted with a histogram over the
checkpoints. It shares no code with A: no segmentation, no bitset, no popcount, a different φ
recurrence and a different counting principle.

### Independent checksum — `src/phisum.cpp`

Φ(N) = Σ_{n≤N} φ(n) mod 2^64 through the identity Σ_{d≤N} Φ(⌊N/d⌋) = N(N+1)/2, in O(N^{2/3}).
A and B print Σφ(n) over everything they sieved, and the two must agree with Φ.

## Verification (`results/verification.json`, 37/37 checks pass)

- Problem-a-Day table (x = 1, 2, 3, 10, 10^2, …, 10^7, 5·10^6): reproduced exactly by A and by B.
- OEIS b-files A061070 (V') and A264810 (V), n = 1..10000: reproduced exactly by A, by B, and by a dense
  per-n recount in B.
- OEIS A221283: V(10^k) for k = 0..10 reproduced exactly by A (k ≤ 8 also by B). This includes
  V(10^9) = 139 847 905 and V(10^10) = 1 311 179 363.
- A vs B: identical V' at all 10 015 common checkpoints up to 10^9, and identical V at all 10 012 common
  checkpoints up to 10^8.
- Σφ checksums: A over n ≤ 10^10 and over n ≤ 63 312 287 507 (the whole sieve), and B over n ≤ 611 291 051
  and n ≤ 10^9, all equal to Φ(N) mod 2^64.
- A: 1100 φ(n) values from the 10^10 run recomputed by plain trial division, 0 mismatches (157 of them at
  n ≤ 10^4, the rest at pseudo-random n in one of every 64 blocks); no odd value > 1 among the marked values.
- Internal: V' ≤ V, E = V − V', V' nondecreasing.

One more external value, compared by hand and not by `compare.py`: V(5·10^8) = 71 399 658 (Ford, Table 1).

### Scope of the verification, per range

- **V'(10^8) and V'(10^9): triply verified by three independent implementations**, with 0 discrepancies:
  A (segmented sieve), B (linear sieve with least preimages) and a third program written from scratch by the
  blind reviewer, `independent/verif_dfs.cpp` (enumeration over factorizations, with neither a sieve of φ nor
  the capture bound); its output up to 10^9 is `independent/verif_dfs_1000000000.csv`.
- **V'(10^10) and V'(10^11): computed only by the main implementation A.** No second implementation covers
  V'(x) for x > 10^9. They are supported by the independent exact sum of φ (Σφ checksum against `phisum`),
  by random spot checks of φ(n) by plain trial division (1100 up to 10^10, 1647 up to 10^11, 0 mismatches),
  by repeatability (the full recomputation of A to 10^10 reproduced the stored results byte for byte, and the
  10^11 run agrees with the 10^10 run at every checkpoint up to 10^10), and by the exact agreement of
  V(10^10) with OEIS A221283.
- **V(10^11) = 12 372 781 988 is taken from OEIS A221283 and was not recomputed here.** The values E(10^11)
  and V(10^11)/V'(10^11) therefore rely on that published value.

What this does **not** cover: V'(x) for 10^9 < x ≤ 10^10 is checked only through A. The Σφ checksum is an
aggregate test: it detects any error in the φ(n) that does not cancel in the sum, but it does not certify each
φ(n), nor the marking of the bitset. The bitset/popcount logic is the same code that matches B up to 10^9 (V')
and A221283 up to 10^10 (V). Likewise V(x) at the non-powers of ten above 10^8, other than 5·10^8, comes only
from A. A and B are separate programs, but both rely on the same capture bound for V.

## x = 10^11

`results/a_vprime_1e11.csv` comes from a V'-only run of A up to 10^11 (`--nmax 100000000000`: sieve
n ≤ 10^11, a 6.25 GB bitset, 7 threads, 1766 s, peak RSS 6.0 GiB). Its checks: Σ_{n≤10^11} φ(n) mod 2^64
equals the independent Φ(10^11); 1647 trial-division spot checks with no mismatch; every V' up to 10^9
matches B and every V' up to 10^10 matches the separate 10^10 run of the same program. Because N(10^10) ≤ 10^11, this run also
recomputes V(10^k) for k ≤ 10, all equal to A221283. Above 10^10 the only verification is these
invariants; no second implementation covers V'(2·10^10), V'(5·10^10) or V'(10^11).
V(10^11) would need sieving to N(10^11) = 654 226 970 908, which we did not run. The ratio quoted at
10^11 uses the published V(10^11) = 12 372 781 988 (A221283).

## Reproducing

```
./reproduce.sh               # quick: build, edge cases, A and B to 10^8, all checks, ~3 min, < 3 GiB
./reproduce.sh --full        # also recompute A to 10^10 (~25 min on 7–8 cores, 0.7 GiB) and B to 10^9 (~8 GiB)
./reproduce.sh --threads 4   # choose the number of threads
```

Exit status 0 means every check passed. Needs g++ (C++17, OpenMP) and python3; nothing else.
Measured on a 12-core workstation: A to 10^10 took 1408 s with 7 threads (V' phase 232 s), peak RSS
728 MiB; B to 10^9 took 95 s, peak RSS 7.6 GiB.

## Files

- `src/` — `totient_sieve.cpp` (A), `minpre_linear.cpp` (B), `phisum.cpp` (checksum), `compare.py` (all checks)
- `results/` — `a_1e10.csv`, `a_vprime_1e11.csv`, `b_1e8.csv`, `b_1e9.csv`, `b_dense_1_10000.csv`, `table.csv`, `verification.json`
- `logs/` — run summaries (timings, checksums, peak memory)
- `work/` — scratch outputs written by `reproduce.sh` (created on demand)
- `independent/` — `verif_dfs.cpp`, the third independent implementation written by the blind reviewer, and `verif_dfs_1000000000.csv`, its output up to 10^9
- `oeis/` — the OEIS data the checks compare against (b-files of A061070, A264810; terms of A221283)

## References

- Erdős Problem #417, https://www.erdosproblems.com/417
- Erdős Problem a Day, problem 417 and its working report (28 July 2026), https://erdosproblemaday.com/problem/417
- OEIS A061070, A264810, A221283, https://oeis.org
- K. Ford, *The distribution of totients*, Ramanujan J. 2 (1998) 67–151 (revised version 2013).
- H. Maier and C. Pomerance, *On the number of distinct values of Euler's φ-function*, Acta Arith. 49 (1988) 263–275.
