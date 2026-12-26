# Erdős Problem #313 — Primary Pseudoperfect Numbers

Kernel-verified Lean 4 formalization of the structural theory, odd-solution obstruction,
complete small-cardinality classification (`|P| ≤ 4`), and `native_decide`-free verification
of all 8 known terms of OEIS [A054377](https://oeis.org/A054377), directly over the verbatim
definitions of `google-deepmind/formal-conjectures`.

## Scope and Honesty

- **What remains open:**
  - **Erdős Problem #313** (stated in two equivalent forms in `FormalConjectures/ErdosProblems/313.lean`: `erdos313Solutions.Infinite` and `Set.Infinite {n | IsPrimaryPseudoperfect n}`) — whether there are infinitely many primary pseudoperfect numbers — remains **open**.
  - The related question of whether any **odd** primary pseudoperfect number exists also remains **open**.
- **What this package proves in Lean 4 (26 theorems, 0 `sorry`, 0 `admit`, 0 `native_decide`):**
  1. **Fundamental product theorem & uniqueness** (`prod_eq_of_mem_solutions`, `squarefree_of_isPrimaryPseudoperfect`, `primeFactors_eq_of_mem_solutions`, `unique_primes_of_mem_solutions`): every solution `(m, P) ∈ erdos313Solutions` forces `m = ∏ p ∈ P, p`, `Squarefree m`, and `P = m.primeFactors`, establishing the exact equivalence of the two open conjecture statements in `FormalConjectures` (`infinite_solutions_iff_infinite_primaryPseudoperfect`).
  2. **Integer characterization, Butske–Jaje–Mayernik congruences, and pseudoperfect property** (`integer_eq_of_mem_solutions`, `mem_solutions_iff_integer_eq`, `bjm_congruence_of_mem_solutions`, `bjm_prod_congruence_of_mem_solutions`, `is_sum_of_proper_divisors`): exact characterization of `(m, P) ∈ erdos313Solutions` by `2 ≤ m`, `P.Nonempty`, `∀ p ∈ P, p.Prime`, `m = ∏ p ∈ P, p`, and `1 + ∑ p ∈ P, m / p = m`; the simultaneous congruences `p ∣ m / p + 1` for all `p ∈ P`; and proof that every solution with `|P| ≥ 2` is a sum of distinct proper divisors.
  3. **Sylvester lifting lemma** (`sylvester_lift`, `sylvester_lift_isPrimaryPseudoperfect`): whenever `(m, P)` is a solution and `m + 1` is prime, `(m * (m + 1), insert (m + 1) P)` is a solution (generating `2 → 6 → 42 → 1806` and `47058 → 2214502422`).
  4. **Odd-solution obstruction** (`even_card_of_odd`, `card_ge_ten_of_odd`, `two_mem_of_card_le_nine`, `even_of_card_le_nine`, `odd_primary_pseudoperfect_ge`): any odd primary pseudoperfect number must have `Even P.card`, at least `10` distinct odd prime factors (so every solution with `|P| ≤ 9` is even and contains `2`), and `m ≥ 100,280,245,065 = 3·5·7·11·13·17·19·23·29·31`.
  5. **Complete exact classification for `|P| ≤ 4`** (`solutions_card_one`, `solutions_card_two`, `solutions_card_three`, `solutions_card_four`): algebraic classification showing the unique solutions are `(2, {2})`, `(6, {2, 3})`, `(42, {2, 3, 7})`, and `(1806, {2, 3, 7, 43})`.
  6. **All 8 known terms of OEIS A054377 certified purely in the Lean 4 kernel** (`solution_47058`, `solution_2214502422`, `solution_52495396602`, `solution_8490421583559688410706771261086`, `exists_at_least_eight_primary_pseudoperfect`): adapts the statement and outer Finset-cardinality scaffold of `FormalConjectures`'s `erdos_313.variants.exists_at_least_eight_primary_pseudoperfect`, replacing its `native_decide` proof of the 8th term with kernel-verified Lucas–Pratt primality certificates (`lucas_primality` + `powModFuel`) and `native_decide`-free arithmetic.

## Verbatim Upstream Definitions and Adapted Scaffold

From `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/313.lean`
(commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`, 2026-10-14):
- `Erdos313.erdos313Solutions` and `Erdos313.IsPrimaryPseudoperfect` are copied verbatim.
- `Erdos313.exists_at_least_eight_primary_pseudoperfect` adapts the statement and outer `Finset.encard` scaffold of `erdos_313.variants.exists_at_least_eight_primary_pseudoperfect`, eliminating `native_decide`.

## Attribution and Prior Literature

- **P. Erdős and R. L. Graham** (1980), *Old and New Problems and Results in Combinatorial Number Theory*, p. 40 ([erdosproblems.com/313](https://www.erdosproblems.com/313)).
- **W. Butske, L. M. Jaje, and D. R. Mayernik** (2000), *On the equation $\sum_{p\mid N} 1/p + 1/N = 1$, pseudoperfect numbers, and perfectly weighted graphs*, Math. Comp. 69 (229), 407–420 (established the congruence `N/p ≡ -1 (mod p)`, the small classifications, and computed the 8 known terms up to `|P| = 8`).
- **J. Sondow and K. MacMillan** (2017), *Primary pseudoperfect numbers, arithmetic progressions, and the Erdős–Moser equation*, Amer. Math. Monthly 124 (3), 232–240.
- **OEIS A054377**: Primary pseudoperfect numbers (`2, 6, 42, 1806, 47058, 2214502422, 52495396602, 8490421583559688410706771261086`).
- **Erdős Problem a Day** ([erdosproblemaday.com/problem/313](https://erdosproblemaday.com/problem/313)): early partial computational run (July 2026); 0 reader submissions at the time of writing.
- **Related Lean 4 work on terminal prime replacements:** `QingCaiA/terminal-splitting` (Dec 2026) studies an integer relaxation of terminal prime replacements rather than the unrestricted `FormalConjectures` definitions `erdos313Solutions` / `IsPrimaryPseudoperfect`.

## Verification

Run the full Lean 4 kernel check (including toolchain/Mathlib pin check, source hygiene, full-coverage `#print axioms` audit, and zero-warning check) together with the independent Python verifier:

```bash
MATHLIB_DIR=/path/to/built/mathlib4 ./reproduce.sh
```

Requirements:
- Lean 4 toolchain `leanprover/lean4:v4.38.0-rc2` (`lean/lean-toolchain`)
- Built `mathlib4` at commit `5159a472ee098f02aac7e2a09a2849a51a57ecff` (`lean/lakefile.toml`)
- Python 3 (standard library only)

## Package Contents

- `lean/Erdos313Structure.lean` — complete Lean 4 formalization (26 theorems + `#print axioms`)
- `lean/lean-toolchain`, `lean/lakefile.toml` — pinned Lean/Mathlib versions
- `verify/verify_313.py` — independent Python verifier (A054377 check, exhaustive `|P| ≤ 5` search, odd-prime harmonic threshold)
- `reproduce.sh` — strict reproduction and axiom/hygiene audit script
- `lean_check.out`, `python_check.out` — recorded verification logs
- `LICENSE`, `NOTICE` — Apache-2.0 license and upstream attribution
