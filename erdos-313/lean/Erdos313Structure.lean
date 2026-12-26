import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Tauto

/-!
# Erdős Problem 313 — Structural Theory, Odd-Solution Obstruction, Small-Cardinality Classification, and Kernel-Certified A054377 Witnesses

This file formalizes structural theorems on primary pseudoperfect numbers directly over the
verbatim definitions `erdos313Solutions` and `IsPrimaryPseudoperfect` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/313.lean`,
commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`, 2026-10-14).

All proofs are checked by the Lean 4 kernel with zero `sorry`, zero `admit`,
zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Erdos313

/-! ## Verbatim definitions from FormalConjectures/ErdosProblems/313.lean -/

/--
This set contains all solutions `(m, P)` to the Erdős problem 313.
A solution is a pair where `m` is an integer `≥ 2` and `P` is a non-empty, finite set of
distinct prime numbers, such that the sum of the reciprocals of the primes in `P` equals `1 - 1/m`.
-/
def erdos313Solutions : Set (ℕ × Finset ℕ) :=
  {(m, P) | 2 ≤ m ∧ P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧ ∑ p ∈ P, (1 : ℚ) / p = 1 - 1 / m}

/--
An integer `n` is a **primary pseudoperfect number** if it is the denominator `m` in a
solution `(m, P)` to the Erdős 313 problem.
-/
def IsPrimaryPseudoperfect (n : ℕ) : Prop := ∃ P, (n, P) ∈ erdos313Solutions

/-! ## Section 1: Fundamental Product Theorem, Squarefreeness, and Uniqueness -/

private lemma prod_pos_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 < ∏ p ∈ P, p :=
  Finset.prod_pos fun p hp => (hP p hp).pos

private lemma prod_erase_mul_eq {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    (∏ q ∈ P.erase p, q) * p = ∏ q ∈ P, q := by
  rw [mul_comm]
  exact Finset.mul_prod_erase P (fun q => q) hp

private lemma sum_div_eq_prod_erase {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (∏ q ∈ P, q) / p = ∑ p ∈ P, ∏ q ∈ P.erase p, q := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← prod_erase_mul_eq hp, Nat.mul_div_cancel _ (hP p hp).pos]

private lemma sum_recip_mul_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (1 : ℚ) / p) * (∏ q ∈ P, q : ℕ) = ∑ p ∈ P, ((∏ q ∈ P.erase p, q : ℕ) : ℚ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p hp).ne_zero
  rw [← prod_erase_mul_eq hp, Nat.cast_mul]
  field_simp [hp0]

private lemma prod_primes_dvd_of_forall_dvd {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ m) : (∏ p ∈ P, p) ∣ m := by
  induction P using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    rw [Finset.prod_cons]
    have hp : p.Prime := hP p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : p ≠ q := fun heq => hps (heq ▸ hq)
      exact hp.coprime_iff_not_dvd.mpr fun h =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp h)
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_cons_self p s))
      (ih hs (fun q hq => hdvd q (Finset.mem_cons_of_mem hq)))

private lemma prime_dvd_finset_prod_iff {P : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ P, q ↔ ∃ q ∈ P, p ∣ q := by
  induction P using Finset.cons_induction with
  | empty => simp [hp.not_dvd_one]
  | cons a s has ih =>
    rw [Finset.prod_cons, hp.dvd_mul, ih]
    simp

/--
**Fundamental Product Theorem.** For every solution `(m, P) ∈ erdos313Solutions`,
`m` equals the product `∏ p ∈ P, p`.
-/
theorem prod_eq_of_mem_solutions {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) : m = ∏ p ∈ P, p := by
  rcases h with ⟨hm2, _, hP, hsum⟩
  set M := ∏ q ∈ P, q
  have hM_pos : 0 < M := prod_pos_of_primes hP
  have hm_pos : 0 < m := by omega
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hq : (∑ p ∈ P, ((∏ q ∈ P.erase p, q : ℕ) : ℚ)) = (M : ℚ) - (M : ℚ) / m := by
    have := congrArg (· * (M : ℚ)) hsum
    rw [sum_recip_mul_prod hP, sub_mul, one_mul, one_div_mul_eq_div] at this
    exact this
  have hq2 : (M : ℚ) + (m : ℚ) * (∑ p ∈ P, ((∏ q ∈ P.erase p, q : ℕ) : ℚ)) = (m : ℚ) * (M : ℚ) := by
    have := congrArg ((m : ℚ) * ·) hq
    rw [mul_sub, mul_div_cancel₀ _ hm0] at this
    linarith
  have hnat : M + m * (∑ p ∈ P, ∏ q ∈ P.erase p, q) = m * M := by
    exact_mod_cast hq2
  have hm_dvd_M : m ∣ M := by
    have : M = m * (M - ∑ p ∈ P, ∏ q ∈ P.erase p, q) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨M - ∑ p ∈ P, ∏ q ∈ P.erase p, q, this⟩
  obtain ⟨k, hk⟩ := hm_dvd_M
  have h_all_dvd : ∀ p ∈ P, p ∣ m := by
    intro p hp
    have hS : k + ∑ q ∈ P, ∏ r ∈ P.erase q, r = M := by
      have : m * (k + ∑ q ∈ P, ∏ r ∈ P.erase q, r) = m * M := by
        rw [mul_add, ← hk, hnat]
      exact Nat.eq_of_mul_eq_mul_left hm_pos this
    by_contra hp_ndvd_m
    have hp_dvd_M : p ∣ M := Finset.dvd_prod_of_mem _ hp
    have hp_dvd_k : p ∣ k := by
      rw [hk] at hp_dvd_M
      exact ((hP p hp).dvd_mul.mp hp_dvd_M).resolve_left hp_ndvd_m
    have hp_dvd_rest : p ∣ ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r := by
      refine Finset.dvd_sum fun q hq => ?_
      have hqp : p ∈ P.erase q := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩
      exact Finset.dvd_prod_of_mem _ hqp
    have hS_split : (∏ r ∈ P.erase p, r) + (k + ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r) = M := by
      rw [← Finset.add_sum_erase _ _ hp] at hS
      linarith
    have hp_dvd_erase : p ∣ ∏ r ∈ P.erase p, r := by
      have h1 : p ∣ k + ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r := dvd_add hp_dvd_k hp_dvd_rest
      have h2 : ∏ r ∈ P.erase p, r = M - (k + ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r) :=
        Nat.eq_sub_of_add_eq hS_split
      rw [h2]
      exact Nat.dvd_sub hp_dvd_M h1
    have hcop : Nat.Coprime p (∏ r ∈ P.erase p, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrP : r ∈ P := Finset.mem_of_mem_erase hr
      have hrne : r ≠ p := Finset.ne_of_mem_erase hr
      exact (hP p hp).coprime_iff_not_dvd.mpr fun hdvd =>
        hrne ((Nat.prime_dvd_prime_iff_eq (hP p hp) (hP r hrP)).mp hdvd).symm
    exact (hP p hp).not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hp_dvd_erase))
  have hM_dvd_m : M ∣ m := prod_primes_dvd_of_forall_dvd hP h_all_dvd
  exact Nat.dvd_antisymm ⟨k, hk⟩ hM_dvd_m

/--
**Integer Equation.** Every solution `(m, P) ∈ erdos313Solutions` satisfies
`1 + ∑ p ∈ P, m / p = m`.
-/
theorem integer_eq_of_mem_solutions {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) : 1 + ∑ p ∈ P, m / p = m := by
  have hm_eq := prod_eq_of_mem_solutions h
  rcases h with ⟨hm2, _, hP, hsum⟩
  have hq : (∑ p ∈ P, ((∏ q ∈ P.erase p, q : ℕ) : ℚ)) = (m : ℚ) - 1 := by
    have := congrArg (· * (m : ℚ)) hsum
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    rw [sub_mul, one_mul, one_div_mul_cancel hm0] at this
    rw [hm_eq] at this ⊢
    rw [sum_recip_mul_prod hP] at this
    exact this
  have hnat : 1 + ∑ p ∈ P, ∏ q ∈ P.erase p, q = m := by
    have hq' : (1 : ℚ) + (∑ p ∈ P, ((∏ q ∈ P.erase p, q : ℕ) : ℚ)) = (m : ℚ) := by linarith
    exact_mod_cast hq'
  rw [← sum_div_eq_prod_erase hP, ← hm_eq] at hnat
  exact hnat

/--
**Exact Integer Characterization** of `erdos313Solutions`.
-/
theorem mem_solutions_iff_integer_eq {m : ℕ} {P : Finset ℕ} :
    (m, P) ∈ erdos313Solutions ↔
      2 ≤ m ∧ P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧ m = ∏ p ∈ P, p ∧ 1 + ∑ p ∈ P, m / p = m := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, prod_eq_of_mem_solutions h, integer_eq_of_mem_solutions h⟩
  · rintro ⟨hm2, hne, hP, hm_eq, hint⟩
    refine ⟨hm2, hne, hP, ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have hq : (∑ p ∈ P, (1 : ℚ) / p) * (m : ℚ) = (m : ℚ) - 1 := by
      rw [hm_eq, sum_recip_mul_prod hP]
      have hnat : 1 + ∑ p ∈ P, ∏ q ∈ P.erase p, q = ∏ q ∈ P, q := by
        rwa [← sum_div_eq_prod_erase hP, ← hm_eq]
      have hq' : (1 : ℚ) + ∑ p ∈ P, ((∏ q ∈ P.erase p, q : ℕ) : ℚ) = ((∏ q ∈ P, q : ℕ) : ℚ) := by
        exact_mod_cast hnat
      linarith
    have hsub : (1 : ℚ) - 1 / m = ((m : ℚ) - 1) / m := by field_simp [hm0]
    rw [hsub, eq_div_iff hm0]
    exact hq

private lemma squarefree_prod_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.cons_induction with
  | empty => exact squarefree_one
  | cons p s hps ih =>
    rw [Finset.prod_cons]
    have hp : p.Prime := hP p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : p ≠ q := fun heq => hps (heq ▸ hq)
      exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

/-- Every primary pseudoperfect number is squarefree. -/
theorem squarefree_of_isPrimaryPseudoperfect {n : ℕ} (hn : IsPrimaryPseudoperfect n) :
    Squarefree n := by
  obtain ⟨P, hP⟩ := hn
  rw [prod_eq_of_mem_solutions hP]
  exact squarefree_prod_of_primes hP.2.2.1

/-- For any solution `(m, P)`, the set `P` is precisely `m.primeFactors`. -/
theorem primeFactors_eq_of_mem_solutions {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) : m.primeFactors = P := by
  have hm_eq := prod_eq_of_mem_solutions h
  have hP := h.2.2.1
  ext p
  rw [Nat.mem_primeFactors, hm_eq]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hq, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hpq]
  · intro hp
    exact ⟨hP p hp, Finset.dvd_prod_of_mem _ hp, (prod_pos_of_primes hP).ne'⟩

/-- **Uniqueness of `P`.** Each primary pseudoperfect number `m` determines its prime set `P` uniquely. -/
theorem unique_primes_of_mem_solutions {m : ℕ} {P Q : Finset ℕ}
    (hP : (m, P) ∈ erdos313Solutions) (hQ : (m, Q) ∈ erdos313Solutions) : P = Q := by
  rw [← primeFactors_eq_of_mem_solutions hP, primeFactors_eq_of_mem_solutions hQ]

/--
**Equivalence of the two open conjectures in FormalConjectures.**
`erdos313Solutions` is infinite if and only if `{n | IsPrimaryPseudoperfect n}` is infinite.
-/
theorem infinite_solutions_iff_infinite_primaryPseudoperfect :
    erdos313Solutions.Infinite ↔ Set.Infinite {n | IsPrimaryPseudoperfect n} := by
  constructor
  · intro hinf
    have hinj : Set.InjOn Prod.fst erdos313Solutions := by
      rintro ⟨m₁, P₁⟩ h₁ ⟨m₂, P₂⟩ h₂ (hm : m₁ = m₂)
      subst hm
      exact Prod.ext rfl (unique_primes_of_mem_solutions h₁ h₂)
    have himg : Prod.fst '' erdos313Solutions = {n | IsPrimaryPseudoperfect n} := by
      ext n
      simp [IsPrimaryPseudoperfect]
    rw [← himg]
    exact hinf.image hinj
  · intro hinf
    have himg : Prod.fst '' erdos313Solutions = {n | IsPrimaryPseudoperfect n} := by
      ext n
      simp [IsPrimaryPseudoperfect]
    rw [← himg] at hinf
    exact hinf.of_image

/-! ## Section 2: Butske–Jaje–Mayernik Congruence and Pseudoperfect Property -/

/--
**Butske–Jaje–Mayernik (2000) Congruence.** For every `(m, P) ∈ erdos313Solutions` and every
`p ∈ P`, `p ∣ m / p + 1` (equivalently `m / p ≡ -1 (mod p)`).
-/
theorem bjm_congruence_of_mem_solutions {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) {p : ℕ} (hp : p ∈ P) : p ∣ m / p + 1 := by
  have hm_eq := prod_eq_of_mem_solutions h
  have hint := integer_eq_of_mem_solutions h
  have hP := h.2.2.1
  have hsplit : (m / p + 1) + ∑ q ∈ P.erase p, m / q = m := by
    rw [← Finset.add_sum_erase _ _ hp] at hint
    linarith
  have hp_dvd_m : p ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ hp
  have hp_dvd_rest : p ∣ ∑ q ∈ P.erase p, m / q := by
    refine Finset.dvd_sum fun q hq => ?_
    have hqP : q ∈ P := Finset.mem_of_mem_erase hq
    have hdiv : m / q = ∏ r ∈ P.erase q, r := by
      rw [hm_eq, ← prod_erase_mul_eq hqP, Nat.mul_div_cancel _ (hP q hqP).pos]
    rw [hdiv]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩)
  have hsub : m / p + 1 = m - ∑ q ∈ P.erase p, m / q := Nat.eq_sub_of_add_eq hsplit
  rw [hsub]
  exact Nat.dvd_sub hp_dvd_m hp_dvd_rest

/-- Equivalent product form of the Butske–Jaje–Mayernik congruence: `p ∣ (∏ q ∈ P.erase p, q) + 1`. -/
theorem bjm_prod_congruence_of_mem_solutions {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) {p : ℕ} (hp : p ∈ P) :
    p ∣ (∏ q ∈ P.erase p, q) + 1 := by
  have hdiv := bjm_congruence_of_mem_solutions h hp
  have hm_eq := prod_eq_of_mem_solutions h
  have hP := h.2.2.1
  have : m / p = ∏ q ∈ P.erase p, q := by
    rw [hm_eq, ← prod_erase_mul_eq hp, Nat.mul_div_cancel _ (hP p hp).pos]
  rwa [← this]

/--
Every primary pseudoperfect number with at least two prime factors is pseudoperfect (semiperfect):
`m` is the sum of the distinct proper divisors `{1} ∪ {m / p : p ∈ P}`.
-/
theorem is_sum_of_proper_divisors {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) (hcard : 2 ≤ P.card) :
    ∃ D ⊆ m.properDivisors, ∑ d ∈ D, d = m := by
  have hm_eq := prod_eq_of_mem_solutions h
  have hint := integer_eq_of_mem_solutions h
  have hP := h.2.2.1
  have hm_pos : 0 < m := by have := h.1; omega
  refine ⟨insert 1 (P.image (fun p => m / p)), ?_, ?_⟩
  · intro d hd
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact ⟨one_dvd m, by have := h.1; omega⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd'
      have hp_dvd : p ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ hp
      exact ⟨Nat.div_dvd_of_dvd hp_dvd, Nat.div_lt_self hm_pos (hP p hp).one_lt⟩
  · have h1_not_mem : (1 : ℕ) ∉ P.image (fun p => m / p) := by
      intro hmem
      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hmem
      have hp_dvd : p ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ hp
      have hm_eq_p : m = p := by
        have := Nat.div_mul_cancel hp_dvd
        rw [hp1, one_mul] at this
        exact this.symm
      have hpf : m.primeFactors = {p} := by rw [hm_eq_p, (hP p hp).primeFactors]
      rw [primeFactors_eq_of_mem_solutions h] at hpf
      rw [hpf, Finset.card_singleton] at hcard
      omega
    have hinj : Set.InjOn (fun p => m / p) (P : Set ℕ) := by
      intro p hp q hq heq
      dsimp only at heq
      have hp_dvd : p ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ hp
      have hq_dvd : q ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ hq
      have hmul : (m / p) * p = (m / q) * q := by
        rw [Nat.div_mul_cancel hp_dvd, Nat.div_mul_cancel hq_dvd]
      rw [heq] at hmul
      have hmq_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd) (hP q hq).pos
      exact Nat.eq_of_mul_eq_mul_left hmq_pos hmul
    rw [Finset.sum_insert h1_not_mem, Finset.sum_image (fun a ha b hb => hinj ha hb)]
    exact hint

/-! ## Section 3: Sylvester Lifting Lemma -/

/--
**Sylvester Lifting Lemma.** If `(m, P) ∈ erdos313Solutions` and `m + 1` is prime,
then `m + 1 ∉ P` and `(m * (m + 1), insert (m + 1) P) ∈ erdos313Solutions`.
-/
theorem sylvester_lift {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) (hprime : (m + 1).Prime) :
    m + 1 ∉ P ∧ (m * (m + 1), insert (m + 1) P) ∈ erdos313Solutions := by
  have hm_eq := prod_eq_of_mem_solutions h
  rcases h with ⟨hm2, _, hP, hsum⟩
  have hnotmem : m + 1 ∉ P := by
    intro hmem
    have hdvd : m + 1 ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hmem
    rw [← hm_eq] at hdvd
    have hle : m + 1 ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨hnotmem, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
  · nlinarith
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact hprime
    · exact hP q hq'
  · rw [Finset.sum_insert hnotmem, hsum]
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hm0]
    ring

/-- Corollary of Sylvester lifting for `IsPrimaryPseudoperfect`. -/
theorem sylvester_lift_isPrimaryPseudoperfect {m : ℕ}
    (hm : IsPrimaryPseudoperfect m) (hprime : (m + 1).Prime) :
    IsPrimaryPseudoperfect (m * (m + 1)) := by
  obtain ⟨P, hP⟩ := hm
  exact ⟨insert (m + 1) P, (sylvester_lift hP hprime).2⟩

/-! ## Section 4: Odd Primary Pseudoperfect Obstruction -/

/--
If `(m, P) ∈ erdos313Solutions` has `m` odd, then `P.card` must be even.
-/
theorem even_card_of_odd {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) (hodd : Odd m) : Even P.card := by
  have hm_eq := prod_eq_of_mem_solutions h
  have hint := integer_eq_of_mem_solutions h
  have hterm_odd : ∀ p ∈ P, m / p % 2 = 1 := by
    intro p hp
    have hp_dvd : p ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ hp
    have hmul : (m / p) * p = m := Nat.div_mul_cancel hp_dvd
    have hmod : ((m / p) * p) % 2 = 1 := by rw [hmul]; exact Nat.odd_iff.mp hodd
    rcases Nat.mod_two_eq_zero_or_one (m / p) with h0 | h1
    · exfalso; rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod] at hmod; omega
    · exact h1
  have hsum_mod : (∑ p ∈ P, m / p) % 2 = P.card % 2 := by
    rw [Finset.sum_nat_mod]
    have : ∑ p ∈ P, (m / p) % 2 = ∑ _p ∈ P, 1 := Finset.sum_congr rfl hterm_odd
    rw [this, Finset.sum_const, smul_eq_mul, mul_one]
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hodd
  have h1 : (1 + ∑ p ∈ P, m / p) % 2 = 1 := by rw [hint]; exact hm_mod
  rw [Nat.add_mod, hsum_mod] at h1
  have hcard_mod : P.card % 2 = 0 := by omega
  exact Nat.even_iff.mpr hcard_mod

private lemma ge_7_of_odd_prime_not_mem_S2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : p ∉ ({3, 5} : Finset ℕ)) : 7 ≤ p := by
  by_contra hlt
  push Not at hlt
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  interval_cases p <;> simp_all (config := { decide := true })

private lemma ge_19_of_odd_prime_not_mem_S6 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 17} : Finset ℕ)) : 19 ≤ p := by
  by_contra hlt
  push Not at hlt
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  interval_cases p <;> simp_all (config := { decide := true })

private lemma ge_29_of_odd_prime_not_mem_S8 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) : 29 ≤ p := by
  by_contra hlt
  push Not at hlt
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  interval_cases p <;> simp_all (config := { decide := true })

private lemma ge_37_of_odd_prime_not_mem_S10 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ)) : 37 ≤ p := by
  by_contra hlt
  push Not at hlt
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  interval_cases p <;> simp_all (config := { decide := true })

private lemma finset_inter_union_sdiff (A B : Finset ℕ) : (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp

private lemma sum_recip_le_of_split {P S : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hcard : P.card ≤ S.card)
    (hS_pos : ∀ q ∈ S, 0 < q)
    (hS_le : ∀ q ∈ S, q ≤ B)
    (hP_ge : ∀ p ∈ P \ S, B ≤ p) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ q ∈ S, (1 : ℚ) / q := by
  have hsplitP : ∑ p ∈ P, (1 : ℚ) / p =
      (∑ p ∈ P ∩ S, (1 : ℚ) / p) + ∑ p ∈ P \ S, (1 : ℚ) / p := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), finset_inter_union_sdiff]
  have hsplitS : ∑ q ∈ S, (1 : ℚ) / q =
      (∑ q ∈ P ∩ S, (1 : ℚ) / q) + ∑ q ∈ S \ P, (1 : ℚ) / q := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), finset_inter_union_sdiff]
  rw [hsplitP, hsplitS]
  suffices hdiff : ∑ p ∈ P \ S, (1 : ℚ) / p ≤ ∑ q ∈ S \ P, (1 : ℚ) / q by linarith
  have hcard_sdiff : (P \ S).card ≤ (S \ P).card := by
    have h1 := Finset.card_inter_add_card_sdiff P S
    have h2 := Finset.card_inter_add_card_sdiff S P
    rw [Finset.inter_comm] at h2
    omega
  have hle1 : ∑ p ∈ P \ S, (1 : ℚ) / p ≤ ((P \ S).card : ℚ) * ((1 : ℚ) / B) := by
    calc ∑ p ∈ P \ S, (1 : ℚ) / p
        ≤ ∑ _p ∈ P \ S, (1 : ℚ) / B := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hBp : (B : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr (hP_ge p hp)
          have hBq : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
          exact one_div_le_one_div_of_le hBq hBp
      _ = ((P \ S).card : ℚ) * ((1 : ℚ) / B) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hle2 : ((S \ P).card : ℚ) * ((1 : ℚ) / B) ≤ ∑ q ∈ S \ P, (1 : ℚ) / q := by
    calc ((S \ P).card : ℚ) * ((1 : ℚ) / B)
        = ∑ _q ∈ S \ P, (1 : ℚ) / B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ S \ P, (1 : ℚ) / q := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqS := (Finset.mem_sdiff.mp hq).1
          have hqB : (q : ℚ) ≤ (B : ℚ) := Nat.cast_le.mpr (hS_le q hqS)
          have hqp : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (hS_pos q hqS)
          exact one_div_le_one_div_of_le hqp hqB
  have hcard_q : ((P \ S).card : ℚ) ≤ ((S \ P).card : ℚ) := Nat.cast_le.mpr hcard_sdiff
  have hBpos_q : (0 : ℚ) ≤ (1 : ℚ) / B := by positivity
  exact hle1.trans ((mul_le_mul_of_nonneg_right hcard_q hBpos_q).trans hle2)

private lemma prod_ge_of_split {P S : Finset ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hcard : S.card ≤ P.card)
    (hS_le : ∀ q ∈ S, q ≤ B)
    (hP_ge : ∀ p ∈ P \ S, B ≤ p) :
    ∏ q ∈ S, q ≤ ∏ p ∈ P, p := by
  have hsplitP : ∏ p ∈ P, p = (∏ p ∈ P ∩ S, p) * ∏ p ∈ P \ S, p := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), finset_inter_union_sdiff]
  have hsplitS : ∏ q ∈ S, q = (∏ q ∈ P ∩ S, q) * ∏ q ∈ S \ P, q := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), finset_inter_union_sdiff]
  rw [hsplitP, hsplitS]
  refine Nat.mul_le_mul_left _ ?_
  have hcard_sdiff : (S \ P).card ≤ (P \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff P S
    have h2 := Finset.card_inter_add_card_sdiff S P
    rw [Finset.inter_comm] at h2
    omega
  calc ∏ q ∈ S \ P, q
      ≤ ∏ _q ∈ S \ P, B := Finset.prod_le_prod fun q hq => hS_le q (Finset.mem_sdiff.mp hq).1
    _ = B ^ (S \ P).card := Finset.prod_const B
    _ ≤ B ^ (P \ S).card := Nat.pow_le_pow_right hB hcard_sdiff
    _ = ∏ _p ∈ P \ S, B := (Finset.prod_const B).symm
    _ ≤ ∏ p ∈ P \ S, p := Finset.prod_le_prod hP_ge

/--
**Odd-Solution Obstruction.** Any odd primary pseudoperfect solution `(m, P) ∈ erdos313Solutions`
must have at least `10` distinct odd prime factors.
-/
theorem card_ge_ten_of_odd {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) (hodd : Odd m) : 10 ≤ P.card := by
  have hm_eq := prod_eq_of_mem_solutions h
  have heven := even_card_of_odd h hodd
  rcases h with ⟨hm2, hne, hP, hsum⟩
  have h2_not_mem : 2 ∉ P := by
    intro h2
    have hdvd : 2 ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ h2
    obtain ⟨k, hk⟩ := hodd
    omega
  have hne2 : ∀ p ∈ P, p ≠ 2 := fun p hp heq => h2_not_mem (heq ▸ hp)
  have hcard_ge2 : 2 ≤ P.card := by
    obtain ⟨k, hk⟩ := heven
    have hpos : 0 < P.card := hne.card_pos
    omega
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := heven
  have hcases : P.card ≤ 6 ∨ P.card = 8 := by omega
  rcases hcases with hle6 | heq8
  · let S6 : Finset ℕ := {3, 5, 7, 11, 13, 17}
    have hsum_le : ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ q ∈ S6, (1 : ℚ) / q := by
      refine sum_recip_le_of_split (B := 17) (by omega) (by simpa [S6] using hle6)
        (by intro q hq; fin_cases hq <;> norm_num)
        (by intro q hq; fin_cases hq <;> norm_num)
        (by
          intro p hp
          have hpP := (Finset.mem_sdiff.mp hp).1
          have hpS := (Finset.mem_sdiff.mp hp).2
          have := ge_19_of_odd_prime_not_mem_S6 (hP p hpP) (hne2 p hpP) hpS
          omega)
    have hS6_val : ∑ q ∈ S6, (1 : ℚ) / q = 230456 / 255255 := by simp [S6]; norm_num
    let S2 : Finset ℕ := {3, 5}
    have hm_ge15 : 15 ≤ m := by
      have hprod : ∏ q ∈ S2, q ≤ m := by
        rw [hm_eq]
        exact prod_ge_of_split (B := 5) (by omega) (by simpa [S2] using hcard_ge2)
          (by intro q hq; fin_cases hq <;> norm_num)
          (by
            intro p hp
            have hpP := (Finset.mem_sdiff.mp hp).1
            have hpS := (Finset.mem_sdiff.mp hp).2
            have := ge_7_of_odd_prime_not_mem_S2 (hP p hpP) (hne2 p hpP) hpS
            omega)
      have hS2_prod : ∏ q ∈ S2, q = 15 := by simp [S2]
      omega
    have hinv_le : (1 : ℚ) / m ≤ 1 / 15 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm_ge15)
    linarith
  · let S8 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}
    have hsum_le : ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ q ∈ S8, (1 : ℚ) / q := by
      refine sum_recip_le_of_split (B := 23) (by omega) (by simpa [S8] using heq8.le)
        (by intro q hq; fin_cases hq <;> norm_num)
        (by intro q hq; fin_cases hq <;> norm_num)
        (by
          intro p hp
          have hpP := (Finset.mem_sdiff.mp hp).1
          have hpS := (Finset.mem_sdiff.mp hp).2
          have := ge_29_of_odd_prime_not_mem_S8 (hP p hpP) (hne2 p hpP) hpS
          omega)
    have hS8_val : ∑ q ∈ S8, (1 : ℚ) / q = 111429982 / 111546435 := by simp [S8]; norm_num
    have hm_ge : ∏ q ∈ S8, q ≤ m := by
      rw [hm_eq]
      exact prod_ge_of_split (B := 23) (by omega) (by simpa [S8] using heq8.ge)
        (by intro q hq; fin_cases hq <;> norm_num)
        (by
          intro p hp
          have hpP := (Finset.mem_sdiff.mp hp).1
          have hpS := (Finset.mem_sdiff.mp hp).2
          have := ge_29_of_odd_prime_not_mem_S8 (hP p hpP) (hne2 p hpP) hpS
          omega)
    have hS8_prod : ∏ q ∈ S8, q = 111546435 := by decide
    rw [hS8_prod] at hm_ge
    have hinv_le : (1 : ℚ) / m ≤ 1 / 111546435 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm_ge)
    linarith

private lemma odd_prod_of_forall_odd {P : Finset ℕ} (hodd : ∀ p ∈ P, Odd p) :
    Odd (∏ p ∈ P, p) := by
  induction P using Finset.cons_induction with
  | empty => exact odd_one
  | cons p s hps ih =>
    rw [Finset.prod_cons]
    exact (hodd p (Finset.mem_cons_self p s)).mul
      (ih (fun q hq => hodd q (Finset.mem_cons_of_mem hq)))

/-- Every solution with at most `9` prime factors must contain `2`. -/
theorem two_mem_of_card_le_nine {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) (hcard : P.card ≤ 9) : 2 ∈ P := by
  by_contra h2
  have hm_eq := prod_eq_of_mem_solutions h
  have hodd : Odd m := by
    rw [hm_eq]
    exact odd_prod_of_forall_odd fun p hp =>
      (h.2.2.1 p hp).odd_of_ne_two (fun heq => h2 (heq ▸ hp))
  have hge := card_ge_ten_of_odd h hodd
  omega

/-- Every solution with at most `9` prime factors has `m` even. -/
theorem even_of_card_le_nine {m : ℕ} {P : Finset ℕ}
    (h : (m, P) ∈ erdos313Solutions) (hcard : P.card ≤ 9) : Even m := by
  have h2 := two_mem_of_card_le_nine h hcard
  have hm_eq := prod_eq_of_mem_solutions h
  exact even_iff_two_dvd.mpr (hm_eq ▸ Finset.dvd_prod_of_mem _ h2)

/--
**Lower Bound on Odd Primary Pseudoperfect Numbers.**
Every odd primary pseudoperfect number satisfies `m ≥ 100280245065`
(`= 3 · 5 · 7 · 11 · 13 · 17 · 19 · 23 · 29 · 31`).
-/
theorem odd_primary_pseudoperfect_ge {m : ℕ}
    (hm : IsPrimaryPseudoperfect m) (hodd : Odd m) : 100280245065 ≤ m := by
  obtain ⟨P, h⟩ := hm
  have hm_eq := prod_eq_of_mem_solutions h
  have hge10 := card_ge_ten_of_odd h hodd
  have hP := h.2.2.1
  have h2_not_mem : 2 ∉ P := by
    intro h2
    have hdvd : 2 ∣ m := by rw [hm_eq]; exact Finset.dvd_prod_of_mem _ h2
    obtain ⟨k, hk⟩ := hodd
    omega
  have hne2 : ∀ p ∈ P, p ≠ 2 := fun p hp heq => h2_not_mem (heq ▸ hp)
  let S10 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
  have hprod_ge : ∏ q ∈ S10, q ≤ m := by
    rw [hm_eq]
    exact prod_ge_of_split (B := 31) (by omega) (by simpa [S10] using hge10)
      (by intro q hq; fin_cases hq <;> norm_num)
      (by
        intro p hp
        have hpP := (Finset.mem_sdiff.mp hp).1
        have hpS := (Finset.mem_sdiff.mp hp).2
        have := ge_37_of_odd_prime_not_mem_S10 (hP p hpP) (hne2 p hpP) hpS
        omega)
  have hS10_prod : ∏ q ∈ S10, q = 100280245065 := by simp [S10]
  omega

/-! ## Section 5: Complete Exact Classification for `|P| ≤ 4` -/

/-- Unique solution with `|P| = 1`: `(2, {2})`. -/
theorem solutions_card_one {m : ℕ} {P : Finset ℕ} :
    ((m, P) ∈ erdos313Solutions ∧ P.card = 1) ↔ m = 2 ∧ P = {2} := by
  constructor
  · rintro ⟨h, hcard⟩
    have h2 := two_mem_of_card_le_nine h (by omega)
    have hP_eq : P = {2} := by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.mem_singleton] at h2
      rw [h2]
    have hm_eq := prod_eq_of_mem_solutions h
    rw [hP_eq, Finset.prod_singleton] at hm_eq
    exact ⟨hm_eq, hP_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num [erdos313Solutions], by simp⟩

/-- Unique solution with `|P| = 2`: `(6, {2, 3})`. -/
theorem solutions_card_two {m : ℕ} {P : Finset ℕ} :
    ((m, P) ∈ erdos313Solutions ∧ P.card = 2) ↔ m = 6 ∧ P = {2, 3} := by
  constructor
  · rintro ⟨h, hcard⟩
    have h2 := two_mem_of_card_le_nine h (by omega)
    have hm_eq := prod_eq_of_mem_solutions h
    have hint := integer_eq_of_mem_solutions h
    have hP := h.2.2.1
    have hcard_er : (P.erase 2).card = 1 := by rw [Finset.card_erase_of_mem h2]; omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hP_eq : P = {2, p} := by
      rw [← Finset.insert_erase h2, hp_eq]
    have hp_mem : p ∈ P.erase 2 := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp_mem
    have hp_prime : p.Prime := hP p (Finset.mem_of_mem_erase hp_mem)
    rw [hP_eq] at hm_eq hint
    rw [Finset.prod_pair hp_ne2.symm] at hm_eq
    rw [Finset.sum_pair hp_ne2.symm, hm_eq] at hint
    have hdiv1 : 2 * p / 2 = p := Nat.mul_div_cancel_left p (by omega)
    have hdiv2 : 2 * p / p = 2 := Nat.mul_div_cancel 2 hp_prime.pos
    rw [hdiv1, hdiv2] at hint
    have hp3 : p = 3 := by omega
    subst hp3
    exact ⟨by omega, hP_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num [erdos313Solutions], by norm_num⟩

/-- Unique solution with `|P| = 3`: `(42, {2, 3, 7})`. -/
theorem solutions_card_three {m : ℕ} {P : Finset ℕ} :
    ((m, P) ∈ erdos313Solutions ∧ P.card = 3) ↔ m = 42 ∧ P = {2, 3, 7} := by
  constructor
  · rintro ⟨h, hcard⟩
    have h2 := two_mem_of_card_le_nine h (by omega)
    have hm_eq := prod_eq_of_mem_solutions h
    have hint := integer_eq_of_mem_solutions h
    have hP := h.2.2.1
    have hcard_er : (P.erase 2).card = 2 := by rw [Finset.card_erase_of_mem h2]; omega
    obtain ⟨a, b, hab, h_er⟩ := Finset.card_eq_two.mp hcard_er
    obtain ⟨p, q, hpq, h_er'⟩ : ∃ p q, p < q ∧ P.erase 2 = {p, q} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, h_er⟩
      · exact ⟨b, a, hgt, by rw [h_er, Finset.pair_comm]⟩
    have hP_eq : P = {2, p, q} := by rw [← Finset.insert_erase h2, h_er']
    have hp_er : p ∈ P.erase 2 := by rw [h_er']; simp
    have hq_er : q ∈ P.erase 2 := by rw [h_er']; simp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp_er
    have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq_er
    have hp_pr : p.Prime := hP p (Finset.mem_of_mem_erase hp_er)
    have hq_pr : q.Prime := hP q (Finset.mem_of_mem_erase hq_er)
    have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
    have h2_notin : (2 : ℕ) ∉ ({p, q} : Finset ℕ) := by simp [hp2.symm, hq2.symm]
    rw [hP_eq] at hm_eq hint
    rw [Finset.prod_insert h2_notin, Finset.prod_pair hpq.ne] at hm_eq
    rw [Finset.sum_insert h2_notin, Finset.sum_pair hpq.ne, hm_eq] at hint
    have hd2 : 2 * (p * q) / 2 = p * q := Nat.mul_div_cancel_left _ (by omega)
    have hdp : 2 * (p * q) / p = 2 * q := by
      rw [show 2 * (p * q) = (2 * q) * p by ring, Nat.mul_div_cancel _ hp_pr.pos]
    have hdq : 2 * (p * q) / q = 2 * p := by
      rw [show 2 * (p * q) = (2 * p) * q by ring, Nat.mul_div_cancel _ hq_pr.pos]
    rw [hd2, hdp, hdq] at hint
    have hfac : (p - 2) * (q - 2) = 5 := by
      zify [show 2 ≤ p by omega, show 2 ≤ q by omega] at hint ⊢
      nlinarith
    have hp2_le : p - 2 ≤ 5 := by
      have hq_pos : 1 ≤ q - 2 := by omega
      nlinarith
    have hp3_eq : p = 3 ∧ q = 7 := by
      have hlt' : p - 2 < q - 2 := by omega
      have h1 : 1 ≤ p - 2 := by omega
      interval_cases hpm : p - 2 <;> omega
    rcases hp3_eq with ⟨rfl, rfl⟩
    exact ⟨by omega, hP_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num [erdos313Solutions], by norm_num⟩

/-- Unique solution with `|P| = 4`: `(1806, {2, 3, 7, 43})`. -/
theorem solutions_card_four {m : ℕ} {P : Finset ℕ} :
    ((m, P) ∈ erdos313Solutions ∧ P.card = 4) ↔ m = 1806 ∧ P = {2, 3, 7, 43} := by
  constructor
  · rintro ⟨h, hcard⟩
    have h2 := two_mem_of_card_le_nine h (by omega)
    have hm_eq := prod_eq_of_mem_solutions h
    have hint := integer_eq_of_mem_solutions h
    have hP := h.2.2.1
    have hcard_er : (P.erase 2).card = 3 := by rw [Finset.card_erase_of_mem h2]; omega
    obtain ⟨a, b, c, hab, hac, hbc, h_er⟩ := Finset.card_eq_three.mp hcard_er
    obtain ⟨p, q, r, hpq, hqr, h_er'⟩ : ∃ p q r, p < q ∧ q < r ∧ P.erase 2 = {p, q, r} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hac with h2' | h2' <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, h1, h3, h_er⟩
      · exact ⟨a, c, b, h2', h3, by rw [h_er]; ext x; simp; tauto⟩
      · omega
      · exact ⟨c, a, b, h2', h1, by rw [h_er]; ext x; simp; tauto⟩
      · exact ⟨b, a, c, h1, h2', by rw [h_er]; ext x; simp; tauto⟩
      · omega
      · exact ⟨b, c, a, h3, h2', by rw [h_er]; ext x; simp; tauto⟩
      · exact ⟨c, b, a, h3, h1, by rw [h_er]; ext x; simp; tauto⟩
    have hP_eq : P = {2, p, q, r} := by rw [← Finset.insert_erase h2, h_er']
    have hp_er : p ∈ P.erase 2 := by rw [h_er']; simp
    have hq_er : q ∈ P.erase 2 := by rw [h_er']; simp
    have hr_er : r ∈ P.erase 2 := by rw [h_er']; simp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp_er
    have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq_er
    have hr2 : r ≠ 2 := Finset.ne_of_mem_erase hr_er
    have hp_pr : p.Prime := hP p (Finset.mem_of_mem_erase hp_er)
    have hq_pr : q.Prime := hP q (Finset.mem_of_mem_erase hq_er)
    have hr_pr : r.Prime := hP r (Finset.mem_of_mem_erase hr_er)
    have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
    have h2_notin : (2 : ℕ) ∉ ({p, q, r} : Finset ℕ) := by simp [hp2.symm, hq2.symm, hr2.symm]
    have hp_notin : p ∉ ({q, r} : Finset ℕ) := by simp [hpq.ne, (hpq.trans hqr).ne]
    rw [hP_eq] at hm_eq hint
    rw [Finset.prod_insert h2_notin, Finset.prod_insert hp_notin, Finset.prod_pair hqr.ne] at hm_eq
    rw [Finset.sum_insert h2_notin, Finset.sum_insert hp_notin, Finset.sum_pair hqr.ne, hm_eq] at hint
    have hd2 : 2 * (p * (q * r)) / 2 = p * q * r := by
      rw [Nat.mul_div_cancel_left _ (by omega)]; ring
    have hdp : 2 * (p * (q * r)) / p = 2 * q * r := by
      rw [show 2 * (p * (q * r)) = (2 * q * r) * p by ring, Nat.mul_div_cancel _ hp_pr.pos]
    have hdq : 2 * (p * (q * r)) / q = 2 * p * r := by
      rw [show 2 * (p * (q * r)) = (2 * p * r) * q by ring, Nat.mul_div_cancel _ hq_pr.pos]
    have hdr : 2 * (p * (q * r)) / r = 2 * p * q := by
      rw [show 2 * (p * (q * r)) = (2 * p * q) * r by ring, Nat.mul_div_cancel _ hr_pr.pos]
    rw [hd2, hdp, hdq, hdr] at hint
    have heq_alg : 1 + 2 * q * r + 2 * p * r + 2 * p * q = p * q * r := by linarith
    have hp_le6 : p ≤ 6 := by
      by_contra hgt
      have h7 : 7 ≤ p := by omega
      have h1 : 7 * (q * r) ≤ p * q * r := by nlinarith
      have h2' : 2 * p * r < 2 * q * r := by nlinarith
      have h3' : 2 * p * q < 2 * q * r := by nlinarith
      nlinarith
    have hp_cases : p = 3 ∨ p = 5 := by
      interval_cases p
      · left; rfl
      · exfalso; exact absurd hp_pr (by norm_num)
      · right; rfl
      · exfalso; exact absurd hp_pr (by norm_num)
    rcases hp_cases with rfl | rfl
    · have hq7 : 7 ≤ q := by
        by_contra hlt
        have h5 : q ≤ 6 := by omega
        nlinarith
      have hfac : (q - 6) * (r - 6) = 37 := by
        zify [show 6 ≤ q by omega, show 6 ≤ r by omega] at heq_alg ⊢
        nlinarith
      have hq_sub : q - 6 < r - 6 := by omega
      have hq_pos : 1 ≤ q - 6 := by omega
      have hq_le6 : q - 6 ≤ 6 := by nlinarith
      have hqr_eq : q = 7 ∧ r = 43 := by
        interval_cases hqm : q - 6 <;> omega
      rcases hqr_eq with ⟨rfl, rfl⟩
      exact ⟨by omega, hP_eq⟩
    · exfalso
      have hq7 : 7 ≤ q := by
        have h6 : 6 ≤ q := by omega
        by_contra hlt
        have : q = 6 := by omega
        subst this
        exact absurd hq_pr (by norm_num)
      have hr8 : 8 ≤ r := by omega
      have hfac : (3 * q - 10) * (3 * r - 10) = 103 := by
        zify [show 10 ≤ 3 * q by omega, show 10 ≤ 3 * r by omega] at heq_alg ⊢
        nlinarith
      nlinarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num [erdos313Solutions], by norm_num⟩


/-! ## Section 6: Kernel-Certified Witnesses for All 8 Known Terms of OEIS A054377 (Zero native_decide) -/

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, n, m =>
    if n = 0 then 1 % m
    else
      let h := powModFuel fuel a (n / 2) m
      let sq := (h * h) % m
      if n % 2 = 0 then sq else (sq * (a % m)) % m

private lemma zmod_pow_eq_powModFuel (fuel a n p : ℕ) (hfuel : n < 2 ^ fuel) :
    (a : ZMod p) ^ n = ((powModFuel fuel a n p : ℕ) : ZMod p) := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hfuel
    subst hn
    simp [powModFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    simp only [powModFuel]
    split_ifs with h0 heven
    · subst h0; simp [ZMod.natCast_mod]
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
      have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn, pow_mul', pow_two]
      rw [ih (n / 2) hhalf]
      simp [ZMod.natCast_mod]
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
      have hn : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [hn, pow_succ, pow_mul', pow_two]
      rw [ih (n / 2) hhalf]
      simp [ZMod.natCast_mod]

private lemma zmod_pow_eq_one_of_powMod {a n p : ℕ}
    (hfuel : n < 2 ^ 45) (h : powModFuel 45 a n p = 1) :
    (a : ZMod p) ^ n = 1 := by
  rw [zmod_pow_eq_powModFuel 45 a n p hfuel, h]; simp

private lemma zmod_pow_ne_one_of_powMod {a n p : ℕ} (hp : 1 < p)
    (hfuel : n < 2 ^ 45)
    (h1 : powModFuel 45 a n p ≠ 1) (h2 : powModFuel 45 a n p < p) :
    (a : ZMod p) ^ n ≠ 1 := by
  rw [zmod_pow_eq_powModFuel 45 a n p hfuel]
  intro heq
  have h1' : ((1 : ℕ) : ZMod p) = (1 : ZMod p) := by simp
  rw [← h1'] at heq
  have hval := congrArg ZMod.val heq
  have : NeZero p := ⟨by omega⟩
  rw [ZMod.val_natCast_of_lt h2, ZMod.val_natCast_of_lt hp] at hval
  exact h1 hval

private lemma prime_47059 : Nat.Prime 47059 := by
  apply lucas_primality 47059 (2 : ZMod 47059)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 47059 - 1 = 2 * 3 * 11 * 23 * 31 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 23 ∨ q = 31 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h31
      · rcases hq.dvd_mul.mp h1 with h2 | h23
        · rcases hq.dvd_mul.mp h2 with h3 | h11
          · rcases hq.dvd_mul.mp h3 with h2' | h3'
            · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2'
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3'
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
        · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h23
      · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h31
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

private lemma prime_4597 : Nat.Prime 4597 := by
  apply lucas_primality 4597 (5 : ZMod 4597)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 4597 - 1 = 2 ^ 2 * 3 * 383 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 383 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h383
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h383
    rcases hq_mem with rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

private lemma prime_27583 : Nat.Prime 27583 := by
  apply lucas_primality 27583 (3 : ZMod 27583)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 27583 - 1 = 2 * 3 * 4597 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 4597 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h4597
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_4597).mp h4597
    rcases hq_mem with rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

private lemma prime_100788283 : Nat.Prime 100788283 := by
  apply lucas_primality 100788283 (7 : ZMod 100788283)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 100788283 - 1 = 2 * 3 ^ 2 * 7 * 29 * 27583 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 29 ∨ q = 27583 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h27583
      · rcases hq.dvd_mul.mp h1 with h2 | h29
        · rcases hq.dvd_mul.mp h2 with h3 | h7
          · rcases hq.dvd_mul.mp h3 with h2' | h3'
            · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2'
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3')
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
        · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h29
      · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_27583).mp h27583
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

private lemma prime_2217342227 : Nat.Prime 2217342227 := by
  apply lucas_primality 2217342227 (2 : ZMod 2217342227)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 2217342227 - 1 = 2 * 11 * 100788283 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 11 ∨ q = 100788283 := by
      rcases hq.dvd_mul.mp hdvd with h1 | hbig
      · rcases hq.dvd_mul.mp h1 with h2 | h11
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_100788283).mp hbig
    rcases hq_mem with rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

private lemma prime_22129 : Nat.Prime 22129 := by
  apply lucas_primality 22129 (19 : ZMod 22129)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 22129 - 1 = 2 ^ 4 * 3 * 461 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 461 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h461
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h461
    rcases hq_mem with rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

private lemma prime_398323 : Nat.Prime 398323 := by
  apply lucas_primality 398323 (2 : ZMod 398323)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 398323 - 1 = 2 * 3 ^ 2 * 22129 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 22129 := by
      rcases hq.dvd_mul.mp hdvd with h1 | hbig
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3)
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_22129).mp hbig
    rcases hq_mem with rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 4096 in
private lemma prime_78595501069 : Nat.Prime 78595501069 := by
  apply lucas_primality 78595501069 (2 : ZMod 78595501069)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 78595501069 - 1 = 2 ^ 2 * 3 ^ 5 * 7 * 29 * 398323 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 29 ∨ q = 398323 := by
      rcases hq.dvd_mul.mp hdvd with h1 | hbig
      · rcases hq.dvd_mul.mp h1 with h2 | h29
        · rcases hq.dvd_mul.mp h2 with h3 | h7
          · rcases hq.dvd_mul.mp h3 with h2' | h3'
            · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2')
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3')
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
        · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h29
      · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_398323).mp hbig
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 4096 in
private lemma prime_1729101023519 : Nat.Prime 1729101023519 := by
  apply lucas_primality 1729101023519 (11 : ZMod 1729101023519)
  · exact zmod_pow_eq_one_of_powMod (by norm_num) rfl
  · intro q hq hdvd
    have hfac : 1729101023519 - 1 = 2 * 11 * 78595501069 := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 11 ∨ q = 78595501069 := by
      rcases hq.dvd_mul.mp hdvd with h1 | hbig
      · rcases hq.dvd_mul.mp h1 with h2 | h11
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_78595501069).mp hbig
    rcases hq_mem with rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powMod (by norm_num) (by norm_num) (by decide) (by decide)

/-- Explicit kernel-certified witness for the 5th term 47058 of OEIS A054377. -/
theorem solution_47058 : (47058, {2, 3, 11, 23, 31}) ∈ erdos313Solutions := by
  rw [mem_solutions_iff_integer_eq]
  refine ⟨by norm_num, by simp, ?_, by simp, by simp⟩
  intro p hp
  fin_cases hp <;> norm_num

/-- Explicit kernel-certified witness for the 6th term 2214502422 of OEIS A054377 via Sylvester lifting. -/
theorem solution_2214502422 : (2214502422, {2, 3, 11, 23, 31, 47059}) ∈ erdos313Solutions := by
  have h := (sylvester_lift solution_47058 prime_47059).2
  have heq : (47058 * (47058 + 1), insert (47058 + 1) ({2, 3, 11, 23, 31} : Finset ℕ)) =
      (2214502422, {2, 3, 11, 23, 31, 47059}) := by
    apply Prod.ext
    · norm_num
    · ext x; simp; tauto
  rwa [← heq]

/-- Explicit kernel-certified witness for the 7th term 52495396602 of OEIS A054377. -/
theorem solution_52495396602 :
    (52495396602, {2, 3, 11, 17, 101, 149, 3109}) ∈ erdos313Solutions := by
  rw [mem_solutions_iff_integer_eq]
  refine ⟨by norm_num, by simp, ?_, by simp, by simp⟩
  intro p hp
  fin_cases hp <;> norm_num

/-- Explicit kernel-certified witness for the 8th term 8490421583559688410706771261086 of OEIS A054377 (zero native_decide). -/
theorem solution_8490421583559688410706771261086 :
    (8490421583559688410706771261086,
      {2, 3, 11, 23, 31, 47059, 2217342227, 1729101023519}) ∈ erdos313Solutions := by
  rw [mem_solutions_iff_integer_eq]
  refine ⟨by norm_num, by simp, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_47059
    · exact prime_2217342227
    · exact prime_1729101023519
  · repeat (rw [Finset.prod_insert (by simp)])
    rw [Finset.prod_singleton]
    norm_num
  · repeat (rw [Finset.sum_insert (by simp)])
    rw [Finset.sum_singleton]
    have h1 : 8490421583559688410706771261086 / 2 = 4245210791779844205353385630543 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h2 : 8490421583559688410706771261086 / 3 = 2830140527853229470235590420362 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h3 : 8490421583559688410706771261086 / 11 = 771856507596335310064251932826 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h4 : 8490421583559688410706771261086 / 23 = 369148764502595148291598750482 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h5 : 8490421583559688410706771261086 / 31 = 273884567211602851958282943906 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h6 : 8490421583559688410706771261086 / 47059 = 180420782072710606062746154 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h7 : 8490421583559688410706771261086 / 2217342227 = 3829098404465504463018 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    have h8 : 8490421583559688410706771261086 / 1729101023519 = 4910309732094373794 := by
      exact Nat.div_eq_of_eq_mul_left (by norm_num) (by norm_num)
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    norm_num

/--
There are at least 8 primary pseudoperfect numbers (all 8 known terms of OEIS A054377),
proved purely in the Lean 4 kernel without native_decide.
-/
theorem exists_at_least_eight_primary_pseudoperfect :
    8 ≤ (Set.encard {n | IsPrimaryPseudoperfect n}) := by
  let S : Finset ℕ :=
    {2, 6, 42, 1806, 47058, 2214502422, 52495396602,
      8490421583559688410706771261086}
  have hS : (↑S : Set ℕ) ⊆ {n | IsPrimaryPseudoperfect n} := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{2}, (solutions_card_one.mpr ⟨rfl, rfl⟩).1⟩
    · exact ⟨{2, 3}, (solutions_card_two.mpr ⟨rfl, rfl⟩).1⟩
    · exact ⟨{2, 3, 7}, (solutions_card_three.mpr ⟨rfl, rfl⟩).1⟩
    · exact ⟨{2, 3, 7, 43}, (solutions_card_four.mpr ⟨rfl, rfl⟩).1⟩
    · exact ⟨{2, 3, 11, 23, 31}, solution_47058⟩
    · exact ⟨{2, 3, 11, 23, 31, 47059}, solution_2214502422⟩
    · exact ⟨{2, 3, 11, 17, 101, 149, 3109}, solution_52495396602⟩
    · exact ⟨{2, 3, 11, 23, 31, 47059, 2217342227, 1729101023519},
        solution_8490421583559688410706771261086⟩
  calc (8 : ℕ∞)
      = ((S.card : ℕ) : ℕ∞) := by decide
    _ = (↑S : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ ({n | IsPrimaryPseudoperfect n}).encard := Set.encard_le_encard hS

/-! ## Axiom Audit -/

#print axioms prod_eq_of_mem_solutions
#print axioms integer_eq_of_mem_solutions
#print axioms mem_solutions_iff_integer_eq
#print axioms squarefree_of_isPrimaryPseudoperfect
#print axioms primeFactors_eq_of_mem_solutions
#print axioms unique_primes_of_mem_solutions
#print axioms infinite_solutions_iff_infinite_primaryPseudoperfect
#print axioms bjm_congruence_of_mem_solutions
#print axioms bjm_prod_congruence_of_mem_solutions
#print axioms is_sum_of_proper_divisors
#print axioms sylvester_lift
#print axioms sylvester_lift_isPrimaryPseudoperfect
#print axioms even_card_of_odd
#print axioms card_ge_ten_of_odd
#print axioms two_mem_of_card_le_nine
#print axioms even_of_card_le_nine
#print axioms odd_primary_pseudoperfect_ge
#print axioms solutions_card_one
#print axioms solutions_card_two
#print axioms solutions_card_three
#print axioms solutions_card_four
#print axioms solution_47058
#print axioms solution_2214502422
#print axioms solution_52495396602
#print axioms solution_8490421583559688410706771261086
#print axioms exists_at_least_eight_primary_pseudoperfect

end Erdos313
