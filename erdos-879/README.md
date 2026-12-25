# Erdős #879: the strong structure for small `n`, checked by Lean's kernel

Call `S ⊆ {1, …, n}` *admissible* if distinct elements are coprime, and *optimal* if it is
admissible with the largest possible sum, `G(n)`. A prime `p` is *small* if `p² ≤ n`.

**Strong structure at `n`:** no element of *any* optimal set is divisible by two distinct small
primes.

[tunaovul/erdos879-coprime-structure-lean](https://github.com/tunaovul/erdos879-coprime-structure-lean)
proves this in Lean for all sufficiently large `n`, without an explicit bound. This package deals
with the remaining `n`.

## What is established, and how firmly

| Range | Statement | Status |
|---|---|---|
| `1 ≤ n ≤ 200000` | strong structure, for every optimal set | **Lean theorem** `Erdos879Small.strong_small`: no hypotheses, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `n > 200000` | strong structure, given `Tail1` and `Tail2` (below) | Lean theorem `Erdos879Bridge.structure_all` (Mathlib), on top of tunaovul's `struct_of_supply` |
| `Tail1`, `Tail2` up to `4·10⁹` | two inequalities for `π` | exact integer computation, two programs. **Not in Lean** |
| `Tail1`, `Tail2` beyond `4·10⁹` | the same | short argument from Rosser and Schoenfeld (1962), Theorem 1. **Not in Lean** |

So the strong structure holds for **every `n ≥ 1`**, but the proof as a whole is not a Lean theorem:
above 200000 it relies on a sieve computation and on a published explicit estimate for `π(x)`.

**Not addressed:** the first question of Erdős #879, whether `G(n) > H(n) − n^{1+o(1)}`. It is open,
and nothing here bears on it. The second question had already been answered in the negative, by
Kitamura and by tunaovul's theorem.

The result has not been reviewed by anyone outside this project.

## The certificates

Weak duality. Give every prime `x ≤ n` an integer weight `W(x) ≥ 0` such that every `2 ≤ m ≤ n`
satisfies `m ≤ ∑_{x | m} W(x)`. In an admissible set each prime divides at most one element, so
every admissible sum is at most `U = 1 + ∑ W(x)`. If the set contains `a`, the bound improves to
`U − slack(a)`, with `slack(a) = ∑_{x | a} W(x) − a`. Let `T` be an explicit admissible set. If

    slack(a) > U − sum(T)      for every a ≤ n with two distinct small prime factors,

then a set containing such an `a` has a smaller sum than `T`, so it is not optimal.

*Existence versus every optimal set.* An equality `G(n) = G_strong(n)` would only show that *some*
optimal set has the structure. The condition above excludes `a` from *every* optimal set, which is
the statement proved here.

*One certificate covers an interval.* The slack of a bad `a` is of the order of `n`, so a large gap
`U − sum(T)` is harmless, and the same data work for all `n` in an interval `[A, B]`:
477 certificates cover `1..200000`.

Each line of `certs/*.cert` is one certificate:

    A B s  k q_1 … q_k  m x_1 b_1 … x_m b_m

* it covers `A ≤ n ≤ B`, and `s = ⌊√n⌋` on the whole interval;
* `k` is the number of small primes `p_1 < … < p_k`;
* `T` consists of 1, one number for each `p_i`, and all large primes `≤ n` not used as a `q_i`. The
  number for `p_i` is `q_i` times the largest power of `p_i` that fits below `A`. `q_i` is a large
  prime, or 0 for none;
* the weight of a large prime `x` is `x`, plus `b_j` if `x = x_j`;
* the weight of `p_i` is not stored: it is the least one that satisfies the inequalities for the
  `m ≤ B` whose only small prime factor is `p_i`.

`certs/intervals.cert` is the proof data for `1..200000`. `certs/exact.cert` has one certificate
for each `n ≤ 5000` with `U = sum(T)`, which determines `G(n)` exactly.

## Verification

`src/gen.cpp` writes the certificates and is not trusted. Three checkers, all in exact integers:

* `src/verify.cpp` (C++) computes the weights and the slack with formulas.
* `src/verify.py` (Python, standard library) works from the definitions: it goes through every
  `m ≤ B` and builds `T` explicitly. It shares no code with the C++ program.
* `lean/`: `Cert.check` is a small checker, and `strong_of_check` proves that a certificate it
  accepts implies the strong structure for every `n` in its interval. The kernel evaluates the
  checker on the 477 certificates (`decide +kernel`; no `native_decide`).

Sanity checks (`src/sanity.py`):

* `G(n)` agrees with OEIS A186736 for all `n ≤ 2500`.
* `G(n)` agrees with the eight values of the Problem a Day report, up to `G(5000) = 1636901`. That
  report also considers `G_{≤2}`, where elements have at most two prime factors; this is a weaker
  restriction than the strong structure.
* An exhaustive search over all admissible sets confirms `G(n)` and the structure of every optimal
  set for `n ≤ 30`.
* Six damaged certificate files are rejected by both verifiers.

## All `n ≥ 1`

`struct_of_supply` needs `n ≥ 115248` and the inequalities `Supply 5 9 6 n`, `Supply 12 13 48 n`,
which quantify over `d`. `puente/Puente/Main.lean` proves that for `n > 200000` they follow from
two inequalities in one variable (integer divisions):

    Tail1:  π(3Y/10)   + 1 + π((5Y+4)/9)    ≤ π(Y)   for all Y ≥ 1095
    Tail2:  π(13Y/576) + 1 + π((12Y+11)/13) ≤ π(Y)   for all Y ≥ 3098

**Up to `4·10⁹`.** `src/tail.cpp` and `src/tail.py` sieve and use that `π` is monotone, so that
finitely many comparisons cover every `Y`. (`Tail1` fails at `Y = 946`, so the certificates have to
go beyond 115248, as they do.)

**Beyond.** Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*,
Illinois J. Math. 6 (1962), Theorem 1: with `L = log x`,

    (x/L)(1 + 1/(2L)) < π(x)  for x ≥ 59,      π(x) < (x/L)(1 + 3/(2L))  for x > 1.

Let `L = log Y`, let `c₁, c₂` be the two ratios (5/9 and 3/10, or 12/13 and 13/576), and let
`b_i ≥ −log c_i`. Rounding adds at most 1 to one of the counts. Multiplying by `L²/Y`, the
inequality follows from

    h(L) = (1−c₁−c₂) L + 1/2 − ∑ c_i ( b_i L/(L−b_i) + (3/2) (L/(L−b_i))² ) − 2L²/e^L > 0.

The first term increases with `L` and every subtracted term decreases, so one point below
`log(4·10⁹)` suffices. In rational arithmetic `src/tail.py` checks that `e²² < 4·10⁹`, and that
`h(22) > 1.57` for `Tail1` and `h(22) > 0.07` for `Tail2`.

To turn all of this into a Lean theorem one would have to prove `Tail1` and `Tail2` in Lean. That
needs an explicit estimate for `π(x)`; the prime number theorem used by tunaovul gives no bound.

## Running it

    ./reproduce.sh

Needs `g++`, `python3` (standard library only) and [elan](https://github.com/leanprover/elan). The
Lean project does not use Mathlib. The script ends with `ALL CHECKS PASSED` and exit code 0 only if
every step passes. The bridge needs a built Mathlib checkout with the same toolchain
(`leanprover/lean4:v4.38.0-rc2`; it was checked with Mathlib commit `5159a472ee`, and other versions
may name some lemmas differently). It is skipped unless its location is given, and then the last line
says `ALL CHECKS PASSED, EXCEPT THE BRIDGE (NOT RUN)`:

    MATHLIB_DIR=/path/to/mathlib4 ./reproduce.sh

`gen_certs.sh` regenerates the certificates, and `src/lean_data.py` turns them into Lean files.

## Credits

`puente/Puente/StructOfSupply.lean` is copied from tunaovul's repository (commit `c3da65df00`,
Apache-2.0), with the changes listed in its header. The definitions `IsAdmissible` and `IsOptimal`
in it come from formal-conjectures PR #5302 (Kenta Kitamura, Apache-2.0). `certs/b186736.txt` is
the b-file of [OEIS A186736](https://oeis.org/A186736).

## License

This package is distributed under the Apache License 2.0; the full text is in
[`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0). `puente/Puente/StructOfSupply.lean` is derived from
[tunaovul/erdos879-coprime-structure-lean](https://github.com/tunaovul/erdos879-coprime-structure-lean),
which is licensed under Apache-2.0 (see Credits above).
