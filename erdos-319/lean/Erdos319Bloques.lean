import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-- Nucleo aritmetico del lema de bloques (Erdos 319): si la suma `s` de un bloque esta en
`(1/(a L))ℤ`, la suma `r` del resto esta en `(1/(b L))ℤ`, `s + r = 0` y `a, b` son coprimos,
entonces `s ∈ (1/L)ℤ`. -/
theorem erdos319_bloque (s r : ℚ) (a b L : ℤ) (hab : IsCoprime a b)
    (hs : ∃ m : ℤ, s * (a * L) = m) (hr : ∃ n : ℤ, r * (b * L) = n) (h0 : s + r = 0) :
    ∃ k : ℤ, s * L = k := by
  obtain ⟨u, v, huv⟩ := hab
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := hr
  refine ⟨u * m - v * n, ?_⟩
  have h : (u : ℚ) * a + v * b = 1 := by exact_mod_cast huv
  push_cast
  linear_combination (-(s * L)) * h + (u : ℚ) * hm - (v : ℚ) * hn + (v : ℚ) * b * L * h0

#print axioms erdos319_bloque
