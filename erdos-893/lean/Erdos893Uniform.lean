/-
Erdős problem 893: uniform doubling bound for f(n) = Σ_{1 ≤ k ≤ n} τ(2^k - 1).

The definition `Erdos893.f` below is copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/893.lean
(Apache-2.0).

Main result: for every n ≥ 1, 2 * f n < f (2 * n).
More precisely, 2 * f n + n ≤ f (2 * n) for every n (equality holds at n = 0 and n = 1).
This does NOT settle the open question f(2n)/f(n) → ∞.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Basic.Real.Basic

open Finset
open scoped ArithmeticFunction.sigma

namespace Erdos893

/--
Definition of function $f(n) := \sum_{1\leq k\leq n}\tau(2^k-1)$.
Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
-/
def f (n : ℕ) : ℕ :=  ∑ k ∈ Finset.Icc 1 n, σ 0 (2^k - 1)

/-- `2 ≤ 2^m` for `m ≥ 1`. -/
lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- `2^m - 1` and `2^m + 1` are coprime for `m ≥ 1`. -/
lemma coprime_two_pow_sub_one_add_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
  have h2 : 2 ≤ 2 ^ m := two_le_two_pow hm
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hodd : Odd (2 ^ m - 1) := by
    rw [Nat.odd_iff]
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have : 2 ^ m + 1 = 2 + (2 ^ m - 1) := by omega
  rw [this, Nat.coprime_add_self_right, Nat.coprime_two_right]
  exact hodd

/-- `2^(2m) - 1 = (2^m - 1) * (2^m + 1)`. -/
lemma two_pow_two_mul_sub_one (m : ℕ) : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ m = a + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  have hsq : 2 ^ (2 * m) = (a + 1) * (a + 1) := by rw [two_mul, pow_add, ha]
  rw [hsq, ha]
  simp only [Nat.add_sub_cancel]
  have h : (a + 1) * (a + 1) = a * (a + 2) + 1 := by ring
  rw [h, Nat.add_sub_cancel]

/-- `τ(2^(2m) - 1) = τ(2^m - 1) * τ(2^m + 1)` for `m ≥ 1`. -/
lemma sigma_zero_two_pow_two_mul {m : ℕ} (hm : 1 ≤ m) :
    σ 0 (2 ^ (2 * m) - 1) = σ 0 (2 ^ m - 1) * σ 0 (2 ^ m + 1) := by
  rw [two_pow_two_mul_sub_one]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime
    (coprime_two_pow_sub_one_add_one hm)

/-- `τ(2^m + 1) ≥ 2` for `m ≥ 1`, since `2^m + 1 ≥ 3` has at least the divisors `1` and itself. -/
lemma two_le_sigma_zero_two_pow_add_one {m : ℕ} (hm : 1 ≤ m) : 2 ≤ σ 0 (2 ^ m + 1) := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [ArithmeticFunction.sigma_zero_apply]
  have hsub : ({1, 2 ^ m + 1} : Finset ℕ) ⊆ (2 ^ m + 1).divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨dvd_rfl, by omega⟩
  calc 2 = ({1, 2 ^ m + 1} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- `τ(N) ≥ 1` for `N ≥ 1`. -/
lemma one_le_sigma_zero {N : ℕ} (hN : 1 ≤ N) : 1 ≤ σ 0 N := by
  rw [ArithmeticFunction.sigma_zero_apply]
  exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩

/-- Even-index terms: `2 * τ(2^k - 1) ≤ τ(2^(2k) - 1)` for `k ≥ 1`. -/
lemma two_mul_sigma_le_even {k : ℕ} (hk : 1 ≤ k) :
    2 * σ 0 (2 ^ k - 1) ≤ σ 0 (2 ^ (2 * k) - 1) := by
  rw [sigma_zero_two_pow_two_mul hk]
  calc 2 * σ 0 (2 ^ k - 1) = σ 0 (2 ^ k - 1) * 2 := mul_comm _ _
    _ ≤ σ 0 (2 ^ k - 1) * σ 0 (2 ^ k + 1) :=
        Nat.mul_le_mul_left _ (two_le_sigma_zero_two_pow_add_one hk)


/-- Splitting `f (2 * n)` into even and odd indices. -/
lemma f_two_mul_split (n : ℕ) :
    f (2 * n) = ∑ k ∈ Finset.Icc 1 n, σ 0 (2 ^ (2 * k) - 1)
      + ∑ k ∈ Finset.Icc 1 n, σ 0 (2 ^ (2 * k - 1) - 1) := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    have e1 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have hstep : ∀ m, f (m + 1) = f m + σ 0 (2 ^ (m + 1) - 1) := by
      intro m
      simp only [f]
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hodd : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [e1, hstep, hstep, ← e1, ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), hodd]
    ring

/-- **Explicit excess bound.** For every `n`, `2 * f n + n ≤ f (2 * n)`. -/
theorem two_mul_f_add_le_f_two_mul (n : ℕ) : 2 * f n + n ≤ f (2 * n) := by
  rw [f_two_mul_split]
  have heven : 2 * f n ≤ ∑ k ∈ Finset.Icc 1 n, σ 0 (2 ^ (2 * k) - 1) := by
    rw [f, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => two_mul_sigma_le_even (Finset.mem_Icc.1 hk).1
  have hodd : n ≤ ∑ k ∈ Finset.Icc 1 n, σ 0 (2 ^ (2 * k - 1) - 1) := by
    calc n = ∑ _k ∈ Finset.Icc 1 n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
        have hk1 := (Finset.mem_Icc.1 hk).1
        apply one_le_sigma_zero
        have : 2 ≤ 2 ^ (2 * k - 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  omega

/-- **Uniform doubling bound (Erdős 893, partial).** For every `n ≥ 1`, `2 * f n < f (2 * n)`. -/
theorem two_mul_f_lt_f_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 * f n < f (2 * n) := by
  have := two_mul_f_add_le_f_two_mul n
  omega

/-- The same bound as a real inequality of ratios: `2 < f (2 * n) / f n` for `n ≥ 1`. -/
theorem two_lt_ratio {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) < (f (2 * n) : ℝ) / (f n : ℝ) := by
  have hf : 1 ≤ f n := by
    have : σ 0 (2 ^ 1 - 1) ≤ f n :=
      Finset.single_le_sum (f := fun k => σ 0 (2 ^ k - 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
    have h1 : σ 0 (2 ^ 1 - 1) = 1 := by decide
    omega
  have hpos : (0 : ℝ) < f n := by exact_mod_cast hf
  rw [lt_div_iff₀ hpos]
  have h := two_mul_f_lt_f_two_mul hn
  have : ((2 * f n : ℕ) : ℝ) < ((f (2 * n) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- `f` is monotone. -/
theorem f_mono : Monotone f := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-- `f n ≥ n` for every `n`. -/
theorem le_f (n : ℕ) : n ≤ f n := by
  calc n = ∑ _k ∈ Finset.Icc 1 n, 1 := by simp
    _ ≤ f n := Finset.sum_le_sum fun k hk => by
      have hk1 := (Finset.mem_Icc.1 hk).1
      apply one_le_sigma_zero
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      omega

#print axioms coprime_two_pow_sub_one_add_one
#print axioms sigma_zero_two_pow_two_mul
#print axioms f_two_mul_split
#print axioms two_mul_f_add_le_f_two_mul
#print axioms two_mul_f_lt_f_two_mul
#print axioms two_lt_ratio
#print axioms f_mono
#print axioms le_f

end Erdos893
