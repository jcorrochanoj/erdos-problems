# Erdős problem #319 — 36 new exact values of OEIS A402839

**Label: PARTIAL.** 36 new exact values `a(72), …, a(107)` of the sequence OEIS A402839, each with an explicit witness, together with a Lean 4 formalization of the arithmetic core of a block lemma used by the search. The general problem (the asymptotic behaviour of `a(N)`) remains open.

Author: Javier Corrochano.

## Exact statement worked on

Let `a(N)` be the largest `|A|` over sets `A ⊆ {1, …, N}` for which there are signs `δ_n ∈ {+1, −1}` such that

```
∑_{n ∈ A} δ_n / n = 0
```

and

```
∑_{n ∈ A'} δ_n / n ≠ 0    for every non-empty proper subset A' ⊊ A.
```

The empty set is allowed, so `a(N) = 0` when no non-empty set satisfies the conditions (this happens for `N ≤ 5`). This is the quantity asked for in [erdosproblems.com/319](https://www.erdosproblems.com/319), formalized as `erdos_319` in [`FormalConjectures/ErdosProblems/319.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/319.lean), and tabulated as [OEIS A402839](https://oeis.org/A402839). (The same function is called `c(N)` in the asymptotic discussion of the problem.)

## What was known

- OEIS A402839 (Seiichi Manyama, 27 Nov 2026) lists `a(1), …, a(71)`, ending with `a(68) = a(69) = 38` and `a(70) = a(71) = 39`.
- Asymptotically, `(1 − 1/e + o(1)) N ≤ a(N) ≤ N` (lower bound observed by Adenwalla from Croot, *On unit fractions with denominators in short intervals*, Acta Arith. 2001). An unreviewed asymptotic proof claim (`a(N) = N − o(N)`) is listed on erdosproblems.com; it gives no exact values.
- OEIS records the plateau rules `a(p^k) = a(p^k − 1)` and `a(2p) = a(2p − 1)` (`p ≥ 5` prime).

## Result and label

**PARTIAL: 36 new exact values `a(72), …, a(107)`.**

| N | a(N) | witness | upper bound established by |
|---|---|---|---|
| 72–74 | 39 | `results/witnesses/N_72.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 75 | 42 | `results/witnesses/N_75.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 76–79 | 45 | `results/witnesses/N_76.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 80–84 | 46 | `results/witnesses/N_80.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 85–87 | 48 | `results/witnesses/N_85.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 88–89 | 49 | `results/witnesses/N_88.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 90 | 50 | `results/witnesses/N_90.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 91–95 | 51 | `results/witnesses/N_91.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 96–98 | 53 | `results/witnesses/N_96.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 99–101 | 54 | `results/witnesses/N_99.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 102–103 | 55 | `results/witnesses/N_102.json` | `bloques.cpp`, `probador3.cpp`, `rev_opt.cpp` |
| 104 | 55 | `results/witnesses/N_102.json` | `bloques.cpp`, `rev_opt.cpp` (`probador3.cpp` timed out) |
| 105–107 | 56 | `results/witnesses/N_105.json` | `rev_opt.cpp`, `bloques.cpp` |

The full table is in [`results/a_72_107.csv`](results/a_72_107.csv). Since `a(N)` is non-decreasing, a witness with denominators `≤ N` is valid for every larger argument, and an upper bound proved at the last `N` of a plateau applies to the whole plateau. Each witness file is named by the first `N` at which it is used; plateau duplicates are identical.

**Lower bounds (witnesses).** Every witness is a list of pairs `[n, δ_n]`. Each has been checked to have distinct denominators in `{1, …, N}`, signs `±1`, exact sum `0` (rational arithmetic), and exactly two subsets with sum `0` (the empty set and the whole set), counted exhaustively over all `2^|A|` subsets.

The 56-term witness for `N = 105` (also valid for `N = 106, 107`), written as `δ_n · n`:

```
1, −10, −11, −13, −17, −18, −19, −20, −21, −22, −24, −25, 26, −27, −28, −30,
−32, −33, 34, −35, −36, 38, −40, −42, −44, −45, −48, 51, −52, −54, 55, −56,
−57, −60, 63, −65, −66, 68, −70, −72, 75, 77, −78, 80, −84, −85, −88, 90,
91, 95, −96, −99, 100, −102, −104, −105
```

**Upper bounds (optimality).** For each plateau, an exhaustive exact-integer search shows that no valid set of size `a(N) + 1` exists: size 40 for `N = 74`, 43 for 75, 46 for 79, 47 for 84, 49 for 87, 50 for 89, 51 for 90, 52 for 95, 54 for 98, 55 for 101, 56 for 104, and 57 for 107. Each of these searches was completed by at least two independently written C++ programs (see the table). `rev_opt.cpp`, written from scratch by the reviewer, uses all denominators `1..N` without the active-set pruning or the dominance pruning of the search programs.

The searches rely on structural reductions checked on paper (not formalized): a block lemma (denominators are grouped into blocks whose partial sums must lie in `(1/L₀)ℤ` when the total sum is zero, with `L₀ = 2520`), a pruning by the set of subset sums already formed, weight and range bounds, and sign symmetry. `bloques.cpp` also uses a dominance rule between options of the same block; `probador3.cpp` and `rev_opt.cpp` do not.

**Lean 4.** [`lean/Erdos319Bloques.lean`](lean/Erdos319Bloques.lean) proves `erdos319_bloque`: if `s + r = 0`, `s·(aL)` and `r·(bL)` are integers and `a`, `b` are coprime, then `s·L` is an integer. This is the arithmetic core of the block lemma. It compiles with no `sorry` and depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`.

As a validation, the search programs reproduced the 71 published values `a(1), …, a(71)` of OEIS A402839 before computing new ones.

## How to check it

Witnesses (seconds to a few minutes; needs `g++` and `python3`, standard library only):

```bash
cd erdos-319
./reproduce.sh
```

`reproduce.sh` compiles `verification/rev_mitm.cpp` into `build/` and runs three independently written checkers on every file in `results/witnesses/`:

1. `src/verificar.py` — exact `Fraction` sum and exhaustive subset-sum count (dynamic programming);
2. `verification/rev_testigos.py` — exact subset-sum count by prime elimination, plus brute force in `rev_mitm` over all `2^|A|` subsets with no pruning, compared with `results/a_72_107.csv`, and checks that every `N` from 72 to 107 is covered by a witness with denominators `≤ N`;
3. `verification/verif_105.py` — separate check of the 56-term witness for `N = 105`, including that the list printed above matches the JSON.

It ends with `RESULT: all witnesses verified, 0 errors.` and prints the commands below.

Optimality upper bounds (exhaustive searches; minutes on a 12-core machine):

```bash
g++ -O3 -march=native -pthread -o build/rev_opt verification/rev_opt.cpp
./build/rev_opt 0 4 1000 74:40 75:43 79:46 84:47 87:49 89:50 90:51 95:52 98:54 101:55 104:56 107:57
# arguments: default K, threads, seconds per question, then N or N:K. Expect "INFEASIBLE" on every line.

g++ -O3 -march=native -fopenmp -pthread -o build/bloques src/bloques.cpp
./build/bloques 2520 40 8 600 $(seq 1 74)      # usage: bloques L0 k threads seconds n1 n2 ...
./build/bloques 2520 57 8 1200 $(seq 1 107)    # expect "INFEASIBLE"

g++ -O3 -march=native -pthread -o build/probador3 src/probador3.cpp
./build/probador3 74 40 2520 8 600             # usage: probador3 N k L0 threads seconds
```

Lean 4 (from a Mathlib project; checked with Lean `v4.38.0-rc2` and the matching Mathlib):

```bash
lake env lean /path/to/erdos-319/lean/Erdos319Bloques.lean
# expect: 'erdos319_bloque' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files

```
erdos-319/
├── README.md                  this write-up
├── reproduce.sh               verifies all witnesses
├── results/
│   ├── a_72_107.csv           N, a_N, witness file, programs that proved the upper bound
│   └── witnesses/             12 witness files covering N = 72..107
├── src/                       search side: bloques.cpp, probador3.cpp, conductor.py, core.py, sep.cpp, verificar.py, fuentes/b402839.txt (OEIS values a(1)..a(71))
├── verification/              reviewer side: rev_opt.cpp, rev_mitm.cpp, rev_testigos.py, verif_105.py
└── lean/Erdos319Bloques.lean  arithmetic core of the block lemma
```

`conductor.py` imports `core.py`, which loads `libsep.so` (built from `sep.cpp`) and needs `numpy`; it reads the OEIS values from `src/fuentes/b402839.txt`. It is included for completeness and is not needed to check the witnesses.

## What is ours and what isn't

- **Not ours:** the problem statement, due to Erdős, as collected by Thomas F. Bloom at erdosproblems.com/319 and formalized by the Formal Conjectures project (Google DeepMind); the previously known exact values `a(1), …, a(71)` and plateau rules from OEIS A402839 (Seiichi Manyama); the asymptotic bounds of Croot (2001).
- **Ours:** the witnesses and exact values `a(72), …, a(107)`, the search and checking programs in `src/` and `verification/`, and `lean/Erdos319Bloques.lean`.

## Honest limitations

- The general (asymptotic) Erdős problem #319 remains open. Nothing is claimed for `N ≥ 108`.
- Lean 4 formalizes **only** the arithmetic core `erdos319_bloque`. It does not prove any value `a(N)`, the full block lemma, the prunings, or the correctness of the C++ programs. The structural arguments behind the searches were checked on paper.
- The optimality results are computer-assisted exhaustive searches. `bloques.cpp`, `probador3.cpp` and `rev_opt.cpp` are independent implementations, and `rev_opt.cpp` avoids the active-set and dominance prunings, but all three use the same block-decomposition and subset-sum pruning paradigm. There is no certificate from a different kind of solver (SAT/CP-SAT) and no DRAT-style proof certificate yet.
- The upper bound for `a(104) = 55` and for `a(105..107) = 56` rests on `bloques.cpp` and `rev_opt.cpp` only.
- Novelty was checked on 24 December 2026 against erdosproblems.com/319, erdosproblemaday.com/problem/319 and OEIS A402839 (still ending at `a(71) = 39`); no wider literature search was done.

## AI disclosure

The work was produced with Claude Opus 5.6 in two completely independent sessions, directed and reviewed by Javier Corrochano. Session 1 (search) wrote `bloques.cpp` and `probador3.cpp`, found and certified the witnesses and upper bounds for `a(72), …, a(104)`, and wrote `lean/Erdos319Bloques.lean`. Session 2 (blind adversarial review) wrote `rev_opt.cpp` and `rev_mitm.cpp` from scratch, re-verified the witnesses and `a(1), …, a(104)`, and closed `a(105) = a(106) = a(107) = 56` with a new 56-term witness. The Lean file was recompiled separately, and the `N = 105` witness was re-checked with a separate script (`verification/verif_105.py`).
