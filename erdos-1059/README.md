# Erdős Problem 1059: Sharp Uniform Lower Bound, Minimality of 101, Sharpness Witnesses, and OEIS A064152 Discrepancy in Lean 4

[Erdős Problem 1059](https://www.erdosproblems.com/1059) asks whether there are infinitely many primes $p$ such that $p - k!$ is composite for every $k$ with $1 \le k! < p$.
That infinitude question is **open** and is **not** settled here.

## What is proved in Lean 4

All statements below are proved directly against `Nat.Composite` (copied verbatim from [`FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean)) and `Erdos1059.IsFactorial`, `Erdos1059.factorialsLessThanN`, `Erdos1059.AllFactorialSubtractionsComposite` (copied verbatim from [`FormalConjectures/ErdosProblems/1059.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1059.lean), commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`, 2026-10-14).

Let `nextPrime k` denote the least prime strictly greater than `k`.

| Theorem | Statement |
|---|---|
| `Erdos1059.gcd_sub_factorial_eq_one` | `p.Prime → k! < p → Nat.Coprime (p - k!) k!` |
| `Erdos1059.lt_of_prime_dvd_sub_factorial` | `p.Prime → k! < p → r.Prime → r ∣ (p - k!) → k < r` |
| `Erdos1059.nextPrime_sq_le_sub_factorial` | `p.Prime → AllFactorialSubtractionsComposite p → k! < p → (nextPrime k)^2 ≤ p - k!` |
| `Erdos1059.factorial_add_nextPrime_sq_le` | `p.Prime → AllFactorialSubtractionsComposite p → k! < p → k! + (nextPrime k)^2 ≤ p` |
| `Erdos1059.sq_le_sub_factorial_of_least_prime` | Definition-free form for any least prime `q > k`: `q^2 ≤ p - k!` |
| `Erdos1059.not_allFactorialSubtractionsComposite_two` | `¬ AllFactorialSubtractionsComposite 2` |
| `Erdos1059.allFactorialSubtractionsNotPrime_two` | `AllFactorialSubtractionsNotPrime 2` |
| `Erdos1059.oeis_discrepancy_iff` | For prime `p`, `(AllFactorialSubtractionsNotPrime p ∧ ¬ AllFactorialSubtractionsComposite p) ↔ (IsFactorial (p - 1) ∧ ∀ d ∈ factorialsLessThanN p, d < p - 1 → (p - d).Composite)` |
| `Erdos1059.prime_101_mem` | `Nat.Prime 101 ∧ AllFactorialSubtractionsComposite 101` |
| `Erdos1059.lt_101_not_mem` | `∀ p < 101, p.Prime → ¬ AllFactorialSubtractionsComposite p` |
| `Erdos1059.least_prime_is_101` | `IsLeast {p : ℕ \| p.Prime ∧ AllFactorialSubtractionsComposite p} 101` |
| `Erdos1059.sharpness_769` | `Nat.Prime 769 ∧ AllFactorialSubtractionsComposite 769 ∧ 6! < 769 ∧ 769 - 6! = (nextPrime 6)^2` |
| `Erdos1059.prime_6227021089` | `Nat.Prime 6227021089` (Lucas primality certificate with `a = 34`, `p - 1 = 2^5 · 3^2 · 19 · 31 · 36709`) |
| `Erdos1059.sharpness_6227021089` | `Nat.Prime 6227021089 ∧ AllFactorialSubtractionsComposite 6227021089 ∧ 13! < 6227021089 ∧ 6227021089 - 13! = (nextPrime 13)^2` |

Every theorem depends **only** on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. There is **no** `sorry`, `admit`, or `native_decide`.

### Proof summary

1. **Coprimality & sharp lower bound:** Any prime $r \mid \gcd(p - k!, k!)$ divides $(p - k!) + k! = p$, so $r = p$, contradicting $p \mid k!$ when $0 < k! < p$ (since $p \nmid k!$ for $k! < p$). Hence every prime factor of $p - k!$ exceeds $k$, so $\operatorname{minFac}(p - k!) \ge \operatorname{nextPrime}(k)$. Because $p - k!$ is composite, $(\operatorname{minFac}(p - k!))^2 \le p - k!$, yielding $(\operatorname{nextPrime}(k))^2 \le p - k!$.
2. **OEIS A064152 vs. Erdős #1059 discrepancy:** OEIS A064152 tests "$p - k!$ is not prime", which accepts $p - k! = 1$, whereas `Nat.Composite` requires $1 < p - k!$. `oeis_discrepancy_iff` proves that a prime $p$ lies in the difference between the two conventions if and only if $p = k! + 1$ is a factorial prime whose smaller factorial subtractions are all composite (starting with $p = 2$).
3. **Minimality of 101:** Exhaustive kernel-checked witnesses exclude every prime $p < 101$ while certifying `101`.
4. **Sharpness:** `769 = 6! + 7^2` and `6,227,021,089 = 13! + 17^2` are both certified prime (the latter via Mathlib's `lucas_primality` and structurally recursive binary modular exponentiation, without `native_decide`) with explicit factorizations for every subtraction $p - k!$.

### Prior work and what this does not prove

- It does **not** prove that `{p | p.Prime ∧ AllFactorialSubtractionsComposite p}` is infinite; Erdős #1059 remains open.
- The [Erdős Problem a Day working report for #1059](https://erdosproblemaday.com/report/1059) (27 July 2026) already stated and proved informally:
  - the coprimality lemma $\gcd(p - k!, k!) = 1$ and the prime-factor obstruction $r > k$;
  - the sharp lower bound $p - k! \ge \operatorname{nextPrime}(k)^2$;
  - the equality witnesses $p = 769$ ($k = 6$) and $p = 6{,}227{,}021{,}089$ ($k = 13$) with their divisor tables;
  - the OEIS A064152 convention discrepancy at $p = 2$ (and that any discrepancy requires $p = k! + 1$);
  - the strict sequence starting at $101$ and its exact counts up to $10^9$.
- Upstream [`FormalConjectures/ErdosProblems/1059.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1059.lean) already proves `allFactorialSubtractionsComposite_101` (along with `211` and `¬89`), without proving minimality or any structural bound.
- **Contribution of this package:** the complete, axiom-clean Lean 4 formalization of these structural results directly on the verbatim Formal Conjectures definitions, including the exact biconditional `oeis_discrepancy_iff`, the formal minimality theorem `least_prime_is_101`, the kernel-checked Lucas primality and sharpness certificates `sharpness_769` and `sharpness_6227021089`, and an independent Python verifier.

## Independent numerical verification

`verify/verify_1059.py` independently sieves all primes up to `LIMIT` (default `1,000,000`, configurable via CLI argument with minimum `LIMIT >= 1000`), asserts the strict and OEIS A064152 counts at every power of ten from `10^2` through `10^6`, asserts `p = 101` is the minimum and `p = 2` is the unique OEIS-only prime up to `LIMIT`, checks `gcd(p - k!, k!) = 1` and `p - k! >= nextprime(k)^2` for every strict prime and every `k! < p`, independently verifies `p = 6,227,021,089` with deterministic Miller–Rabin (12 prime bases `<= 37`), and scans all equality candidates `k! + nextprime(k)^2` for `1 <= k <= 20`.

## Reproducing

With a built `mathlib4` checkout matching `lean/lakefile.toml` and `lean/lean-toolchain` (Lean `v4.38.0-rc2`):

```bash
MATHLIB_DIR=/path/to/mathlib4 ./reproduce.sh
```

`reproduce.sh` runs:
1. A source hygiene check rejecting any `sorry`, `sorryAx`, `admit`, `native_decide`, or custom `axiom` in code.
2. `lake env lean lean/Erdos1059Bounds.lean` from `MATHLIB_DIR`.
3. A strict axiom and warning audit that fails automatically if any theorem uses an axiom outside `{propext, Classical.choice, Quot.sound}` or if any `sorryAx`, warning, or error appears in Lean's output.
4. `python3 verify/verify_1059.py 1000000`.

On another machine without a prebuilt `mathlib4`, `lean/` is a standard Lake project (`cd lean && lake exe cache get && lake build`).

## Licence

Apache License 2.0 (see `LICENSE` and `NOTICE`).
