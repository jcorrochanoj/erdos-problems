# erdos-problems

Computational and formal work on open Erdős problems, by Javier Corrochano.

| Problem | Contents |
|---|---|
| [Erdős #319](erdos-319/) — minimal signed zero sums of unit fractions (OEIS A402839) | 36 new exact values `a(72)..a(107)` with explicit witnesses, optimality checks by exhaustive search programs, and a Lean 4 proof of the arithmetic core of the block lemma. Label: **partial**. |
| [Erdős #417](erdos-417/) — two ways of counting totient values, V(x)/V'(x) | Exact values of V'(x) at 10^8, 10^9, 10^10 and 10^11 (not found published before), with V(x) recomputed up to 10^10 and cross-checked against OEIS A221283; numerical evidence only, the limit question remains open. Label: **partial**. |
| [Erdős #879](erdos-879/) — strong structure of optimal coprime sets | Lean 4 theorem `strong_small` (no hypotheses, no `sorry`, standard axioms only) proving the strong structure for every optimal set for `1 ≤ n ≤ 200000`, closing the range `n < 115248` left open by tunaovul's Lean development; for `n > 200000`, Lean reduces the statement to two inequalities for `π(x)`, which are checked outside Lean (two independent sieves up to `4·10^9`, plus Rosser–Schoenfeld 1962 beyond). The first question, `G(n) > H(n) − n^{1+o(1)}`, is not addressed. Label: **partial**. |
| [Erdős #893](erdos-893/) — divisor counts of Mersenne numbers, f(2n)/f(n) | Lean 4 proof (no `sorry`, standard axioms only) of the uniform bound `2 * f n < f (2 * n)` for every `n ≥ 1`, on the Formal Conjectures definition, plus the stronger `2 * f n + n ≤ f (2 * n)`; checked independently in Python against OEIS A046801 and A401468 up to 120 terms. The open question (whether the ratio tends to a limit) is not settled. Label: **partial**. |
| [Erdős #1059](erdos-1059/) — primes p such that p − k! is composite for every k with 1 ≤ k! < p | Lean 4 proof (no `sorry`, standard axioms only) of 14 structural theorems on the verbatim Formal Conjectures definitions: the sharp uniform lower bound `(nextPrime k)^2 ≤ p − k!`, the exact minimality of 101, the biconditional characterizing the OEIS A064152 discrepancy, and sharpness witnesses 769 and 6,227,021,089 (Lucas certificate); checked independently in Python up to 10^6. The open infinitude question is not settled. Label: **partial**. |

Each problem directory has its own README with the exact statement, what was known, the result, how to check it, limitations and AI disclosure.
