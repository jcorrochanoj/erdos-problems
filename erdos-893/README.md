# Erdős problem 893: the uniform bound `2 * f n < f (2 * n)` in Lean 4

Let `τ(m)` be the number of positive divisors of `m` and

    f(n) = Σ_{1 ≤ k ≤ n} τ(2^k − 1).

[Erdős problem 893](https://www.erdosproblems.com/893) asks whether `f(2n)/f(n)` tends to a limit.
The statement `f(2n)/f(n) → ∞` is the formulation used in Formal Conjectures.
That question is **open** and is **not** settled here.

## What is proved in Lean

All statements below are about `Erdos893.f`, whose definition is copied verbatim from
[Formal Conjectures, `FormalConjectures/ErdosProblems/893.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/893.lean)
(commit `ba51a28fcd9fb8c75cc13a87075eddf9f4651bd9`).

| Theorem | Statement |
|---|---|
| `Erdos893.two_mul_f_lt_f_two_mul` | `∀ n, 1 ≤ n → 2 * f n < f (2 * n)` |
| `Erdos893.two_mul_f_add_le_f_two_mul` | `∀ n, 2 * f n + n ≤ f (2 * n)` |
| `Erdos893.two_lt_ratio` | `∀ n, 1 ≤ n → (2 : ℝ) < (f (2 * n) : ℝ) / (f n : ℝ)` |
| `Erdos893.sigma_zero_two_pow_two_mul` (lemma) | `τ(2^(2m) − 1) = τ(2^m − 1) · τ(2^m + 1)` for `m ≥ 1` |
| `Erdos893.f_mono` | `Monotone f` |
| `Erdos893.le_f` | `∀ n, n ≤ f n` |

Every one of them depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
There is no `sorry`, `admit` or `native_decide`.

### Proof idea

`2^(2m) − 1 = (2^m − 1)(2^m + 1)` and the two factors are coprime, so
`τ(2^(2m) − 1) = τ(2^m − 1) · τ(2^m + 1) ≥ 2 τ(2^m − 1)`. Splitting the sum up to `2n`
into even and odd indices, the even part is at least `2 f(n)` and the `n` odd-index terms are
at least `1` each, which gives `f(2n) ≥ 2 f(n) + n > 2 f(n)`.

### What this does not prove

* It does not prove that `f(2n)/f(n)` tends to a limit, nor the Formal Conjectures formulation
  `f(2n)/f(n) → ∞`. The uniform lower bound `2 < f(2n)/f(n)` alone does not imply
  `f(2n)/f(n) → ∞`.
* Kovač–Luca (arXiv:2506.04883) already proved that the ratio is unbounded
  (`limsup f(2n)/f(n) = ∞`); that theorem is not reproved here. So unboundedness is known,
  and what remains open is whether the limit exists (the evidence of Kovač–Luca suggests that
  the limit is infinite).
* The uniform bound `f(2n)/f(n) > 2` is elementary. It was already stated, without a Lean
  formalisation, in the working report of Erdős Problem a Day for #893 (28 July 2026,
  https://erdosproblemaday.com/report/893). The contribution of this package is the Lean 4
  formalisation on the Formal Conjectures definition, plus the explicit excess `f(2n) ≥ 2 f(n) + n`.
  That excess bound is an immediate consequence of the same argument (the `n` odd-index terms are
  each at least `1`); the same report also states a different explicit-excess inequality, its eq. (7),
  `f(2n) ≥ 4f(n) − 2P(n) − 2·1_{n≥3} + n`, which uses the Bang–Zsigmondy theorem (a proven theorem) and is not
  formalised here. Lean 4 proofs of the unboundedness variant `erdos_893.variants.unbounded`
  already exist (linked from Formal Conjectures); they are a different statement.

## Numerical check

`verify/verify_893.py` factors every `2^k − 1` for `k ≤ 120` with GNU coreutils `factor`,
checks each factorisation by multiplying it back and by a Miller–Rabin test with 12 fixed prime bases (deterministic below about 3.2·10^23, a probable-prime test above),
builds `τ(2^k − 1)` and `f(n)` from scratch, and compares them with the OEIS b-files of
A046801 and A401468 (120 terms each). It then checks the multiplicativity identity, the strict
inequality for `1 ≤ n ≤ 60`, the excess bound, monotonicity and `f(n) ≥ n`.

## Reproducing

With a built mathlib4 checkout at the revision in `lean/lakefile.toml` (Lean `v4.38.0-rc2`):

    MATHLIB_DIR=/path/to/mathlib4 ./reproduce.sh

This runs `lake env lean lean/Erdos893Uniform.lean` from that checkout (reusing its compiled
Mathlib) and then the Python check. On another machine, `lean/` is a standard Lake project:
`cd lean && lake exe cache get && lake build`.

## Licence

Apache License 2.0 (see `LICENSE` and `NOTICE`).
