/-
Erdős Problem 1059: Sharp uniform lower bound, minimality of 101,
sharpness witnesses (769 and 6,227,021,089), and the exact OEIS A064152 discrepancy.

The definitions `Nat.Composite`, `Erdos1059.IsFactorial`, `Erdos1059.factorialsLessThanN`,
and `Erdos1059.AllFactorialSubtractionsComposite` are copied verbatim from
google-deepmind/formal-conjectures:
- `FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean`
- `FormalConjectures/ErdosProblems/1059.lean` (commit 7db2ea3b91bfbd0ab620215163e6c488bbb916d5)
(Upstream definitions Copyright 2025 The Formal Conjectures Authors, Apache-2.0.)

All theorems below are proved without `sorry`, `admit`, or `native_decide`,
using only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
-/
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/-- Verbatim from `FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean`. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace Erdos1059

/-! ### Verbatim Formal Conjectures definitions -/

def IsFactorial (d : ℕ) : Prop :=
  d ∈ Set.range Nat.factorial

def factorialsLessThanN (n : ℕ) : Set ℕ :=
  { d | d < n ∧ IsFactorial d }

def AllFactorialSubtractionsComposite (n : ℕ) : Prop :=
  ∀ d ∈ factorialsLessThanN n, (n - d).Composite

/-! ### Least prime strictly greater than `k` -/

/-- The least prime strictly greater than `k`. -/
noncomputable def nextPrime (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (k + 1))

lemma nextPrime_spec (k : ℕ) : k + 1 ≤ nextPrime k ∧ (nextPrime k).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (k + 1))

lemma nextPrime_prime (k : ℕ) : (nextPrime k).Prime :=
  (nextPrime_spec k).2

lemma lt_nextPrime (k : ℕ) : k < nextPrime k :=
  Nat.lt_of_succ_le (nextPrime_spec k).1

lemma nextPrime_le_of_prime {k r : ℕ} (hr : r.Prime) (hkr : k < r) :
    nextPrime k ≤ r :=
  Nat.find_min' (Nat.exists_infinite_primes (k + 1)) ⟨Nat.succ_le_of_lt hkr, hr⟩

lemma nextPrime_eq_of_spec {k q : ℕ} (hq : q.Prime) (hkq : k < q)
    (hmin : ∀ r, r.Prime → k < r → q ≤ r) : nextPrime k = q :=
  le_antisymm (nextPrime_le_of_prime hq hkq) (hmin _ (nextPrime_prime k) (lt_nextPrime k))

/-! ### Elementary coprimality and the sharp uniform lower bound -/

/-- If `p` is prime and `k! < p`, then `p - k!` is coprime to `k!`. -/
theorem gcd_sub_factorial_eq_one {p k : ℕ} (hp : p.Prime) (hk : k.factorial < p) :
    Nat.Coprime (p - k.factorial) k.factorial := by
  refine Nat.coprime_of_dvd fun r hr hr1 hr2 => ?_
  have hrp : r ∣ p := by
    have hsum : (p - k.factorial) + k.factorial = p := Nat.sub_add_cancel (le_of_lt hk)
    rw [← hsum]
    exact dvd_add hr1 hr2
  rcases (Nat.dvd_prime hp).mp hrp with rfl | rfl
  · exact hr.ne_one rfl
  · exact absurd (Nat.le_of_dvd (Nat.factorial_pos k) hr2) (not_le_of_gt hk)

/-- Every prime divisor `r` of `p - k!` (for `p` prime and `k! < p`) satisfies `k < r`. -/
theorem lt_of_prime_dvd_sub_factorial {p k r : ℕ} (hp : p.Prime) (hk : k.factorial < p)
    (hr : r.Prime) (hdvd : r ∣ p - k.factorial) : k < r := by
  by_contra hle
  push Not at hle
  have hrk : r ∣ k.factorial := Nat.dvd_factorial hr.pos hle
  have h1 : r ∣ Nat.gcd (p - k.factorial) k.factorial := Nat.dvd_gcd hdvd hrk
  rw [(gcd_sub_factorial_eq_one hp hk).gcd_eq_one] at h1
  exact hr.not_dvd_one h1

/-- **Sharp uniform lower bound**: if `p` is prime, `AllFactorialSubtractionsComposite p`,
and `k! < p`, then `(nextPrime k)^2 ≤ p - k!`. -/
theorem nextPrime_sq_le_sub_factorial {p k : ℕ} (hp : p.Prime)
    (hcomp : AllFactorialSubtractionsComposite p) (hk : k.factorial < p) :
    (nextPrime k) ^ 2 ≤ p - k.factorial := by
  have hmem : k.factorial ∈ factorialsLessThanN p := ⟨hk, ⟨k, rfl⟩⟩
  obtain ⟨hm_gt1, hm_not_prime⟩ := hcomp k.factorial hmem
  set m := p - k.factorial
  have hm_ne1 : m ≠ 1 := ne_of_gt hm_gt1
  have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
  have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmf_gt : k < m.minFac := lt_of_prime_dvd_sub_factorial hp hk hmf_prime hmf_dvd
  have hq_le : nextPrime k ≤ m.minFac := nextPrime_le_of_prime hmf_prime hmf_gt
  have hsq_le : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_not_prime
  exact le_trans (Nat.pow_le_pow_left hq_le 2) hsq_le

/-- Equivalent additive form: `k! + (nextPrime k)^2 ≤ p`. -/
theorem factorial_add_nextPrime_sq_le {p k : ℕ} (hp : p.Prime)
    (hcomp : AllFactorialSubtractionsComposite p) (hk : k.factorial < p) :
    k.factorial + (nextPrime k) ^ 2 ≤ p := by
  have h := nextPrime_sq_le_sub_factorial hp hcomp hk
  omega

/-- Definition-free form of the sharp lower bound without mentioning `nextPrime`. -/
theorem sq_le_sub_factorial_of_least_prime {p k q : ℕ} (hp : p.Prime)
    (hcomp : AllFactorialSubtractionsComposite p) (hk : k.factorial < p)
    (hq : q.Prime) (hkq : k < q) (hmin : ∀ r, r.Prime → k < r → q ≤ r) :
    q ^ 2 ≤ p - k.factorial := by
  rw [← nextPrime_eq_of_spec hq hkq hmin]
  exact nextPrime_sq_le_sub_factorial hp hcomp hk

/-! ### Exact OEIS A064152 vs. Erdős #1059 discrepancy -/

/-- The OEIS A064152 convention: `n - d` is not prime for every factorial `d < n`
(which allows `n - d = 1`). -/
def AllFactorialSubtractionsNotPrime (n : ℕ) : Prop :=
  ∀ d ∈ factorialsLessThanN n, ¬(n - d).Prime

/-- `p = 2` fails the strict Erdős #1059 condition because `2 - 1! = 1` is not composite. -/
theorem not_allFactorialSubtractionsComposite_two : ¬ AllFactorialSubtractionsComposite 2 := by
  intro h
  have hmem : (1 : ℕ) ∈ factorialsLessThanN 2 := ⟨by omega, ⟨1, rfl⟩⟩
  have hc := (h 1 hmem).1
  omega

/-- `p = 2` satisfies the OEIS A064152 "not prime" convention. -/
theorem allFactorialSubtractionsNotPrime_two : AllFactorialSubtractionsNotPrime 2 := by
  intro d ⟨hd_lt, k, hk⟩
  have hd_pos : 0 < d := by rw [← hk]; exact Nat.factorial_pos k
  have hd1 : d = 1 := by omega
  subst hd1
  norm_num

/-- **Exact structural characterization of the OEIS A064152 vs. Erdős #1059 discrepancy**:
a prime `p` satisfies the OEIS "not prime" condition without satisfying the strict
"composite" condition if and only if `p - 1` is a factorial (i.e. `p = k! + 1` is a
factorial prime) and every smaller factorial `d < p - 1` yields a composite `p - d`. -/
theorem oeis_discrepancy_iff {p : ℕ} (hp : p.Prime) :
    (AllFactorialSubtractionsNotPrime p ∧ ¬ AllFactorialSubtractionsComposite p) ↔
    (IsFactorial (p - 1) ∧ ∀ d ∈ factorialsLessThanN p, d < p - 1 → (p - d).Composite) := by
  constructor
  · rintro ⟨hnp, hnc⟩
    have hex : ∃ d ∈ factorialsLessThanN p, ¬(p - d).Composite := by
      by_contra hall
      push Not at hall
      exact hnc hall
    rcases hex with ⟨d₀, hd₀_mem, hd₀_nc⟩
    have hd₀_lt : d₀ < p := hd₀_mem.1
    have hd₀_np : ¬(p - d₀).Prime := hnp d₀ hd₀_mem
    have hd₀_eq : d₀ = p - 1 := by
      have : ¬(1 < p - d₀) := fun h1 => hd₀_nc ⟨h1, hd₀_np⟩
      omega
    refine ⟨hd₀_eq ▸ hd₀_mem.2, fun d hd hdl => ?_⟩
    exact ⟨by omega, hnp d hd⟩
  · rintro ⟨hfac, hsmall⟩
    have hp_pos : 0 < p := hp.pos
    refine ⟨?_, ?_⟩
    · intro d hd
      by_cases hlt : d < p - 1
      · exact (hsmall d hd hlt).2
      · have hd_eq : d = p - 1 := by have := hd.1; omega
        rw [hd_eq, show p - (p - 1) = 1 by omega]
        exact Nat.not_prime_one
    · intro hc
      have hmem : p - 1 ∈ factorialsLessThanN p := ⟨by omega, hfac⟩
      have h1 := (hc (p - 1) hmem).1
      omega

/-! ### Helper lemmas for explicit composite witnesses and structural binary modular exponentiation -/

private lemma composite_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    n.Composite := by
  refine ⟨by nlinarith, ?_⟩
  intro hp
  rcases (Nat.dvd_prime hp).mp ⟨b, h.symm⟩ with h1 | h2
  · omega
  · nlinarith

/-- Helper: if `d ∈ factorialsLessThanN n` and `k₀! ≥ n`, then `d = k!` for some `k < k₀`. -/
private lemma exists_lt_of_mem_factorialsLessThanN {n k₀ d : ℕ}
    (hk₀ : n ≤ k₀.factorial) (hd : d ∈ factorialsLessThanN n) :
    ∃ k < k₀, d = k.factorial := by
  rcases hd with ⟨hd_lt, k, rfl⟩
  refine ⟨k, ?_, rfl⟩
  by_contra hge
  push Not at hge
  have : k₀.factorial ≤ k.factorial := Nat.factorial_le hge
  omega

/-- Structurally recursive binary modular exponentiation (reduces in O(log e) steps in the kernel). -/
private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma zmod_pow_eq_modPowFuel (p a : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → ((a : ZMod p) ^ e) = (modPowFuel fuel a e p : ZMod p)
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [modPowFuel, ZMod.natCast_mod]
  | fuel + 1, e, he => by
    unfold modPowFuel
    split_ifs with h0 heven
    · subst h0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      have heq : e = e / 2 + e / 2 := by omega
      conv_lhs => rw [heq, pow_add, zmod_pow_eq_modPowFuel p a fuel (e / 2) hlt]
      simp [ZMod.natCast_mod, Nat.cast_mul]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_lhs => rw [heq, pow_succ, pow_add, zmod_pow_eq_modPowFuel p a fuel (e / 2) hlt]
      simp [ZMod.natCast_mod, Nat.cast_mul]

private lemma zmod_pow_eq_one_of_modPowFuel {p a e fuel : ℕ}
    (he : e < 2 ^ fuel) (h : modPowFuel fuel a e p = 1) :
    ((a : ZMod p) ^ e) = 1 := by
  rw [zmod_pow_eq_modPowFuel p a fuel e he, h]
  simp

private lemma zmod_pow_ne_one_of_modPowFuel {p a e fuel r : ℕ} (hp : 1 < p)
    (he : e < 2 ^ fuel) (h : modPowFuel fuel a e p = r) (hr1 : r ≠ 1) (hrp : r < p) :
    ((a : ZMod p) ^ e) ≠ 1 := by
  rw [zmod_pow_eq_modPowFuel p a fuel e he, h]
  intro heq
  have hval := congrArg ZMod.val heq
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrp, ZMod.val_one] at hval
  exact hr1 hval

/-! ### Exact minimality of `p = 101` -/

/-- `101` is prime and satisfies `AllFactorialSubtractionsComposite 101`. -/
theorem prime_101_mem : Nat.Prime 101 ∧ AllFactorialSubtractionsComposite 101 := by
  refine ⟨by norm_num, fun d hd => ?_⟩
  rcases exists_lt_of_mem_factorialsLessThanN (k₀ := 5) (by decide) hd with ⟨k, hk, rfl⟩
  interval_cases k
  · exact composite_of_mul (a := 2) (b := 50) (by omega) (by omega) (by decide)
  · exact composite_of_mul (a := 2) (b := 50) (by omega) (by omega) (by decide)
  · exact composite_of_mul (a := 9) (b := 11) (by omega) (by omega) (by decide)
  · exact composite_of_mul (a := 5) (b := 19) (by omega) (by omega) (by decide)
  · exact composite_of_mul (a := 7) (b := 11) (by omega) (by omega) (by decide)

private lemma not_comp_of_prime_sub {p k : ℕ} (hk : k.factorial < p)
    (hp : (p - k.factorial).Prime) : ¬ AllFactorialSubtractionsComposite p := by
  intro h
  exact (h k.factorial ⟨hk, ⟨k, rfl⟩⟩).2 hp

/-- No prime strictly less than `101` satisfies `AllFactorialSubtractionsComposite`. -/
theorem lt_101_not_mem : ∀ p < 101, p.Prime → ¬ AllFactorialSubtractionsComposite p := by
  intro p hlt hp
  interval_cases p
  all_goals first
    | exact absurd hp (by decide)
    | exact not_allFactorialSubtractionsComposite_two
    | exact not_comp_of_prime_sub (k := 1) (by decide) (by decide)
    | exact not_comp_of_prime_sub (k := 2) (by decide) (by decide)
    | exact not_comp_of_prime_sub (k := 3) (by decide) (by decide)
    | exact not_comp_of_prime_sub (k := 4) (by decide) (by decide)

/-- **`101` is the least prime** satisfying `AllFactorialSubtractionsComposite`. -/
theorem least_prime_is_101 :
    IsLeast {p : ℕ | p.Prime ∧ AllFactorialSubtractionsComposite p} 101 := by
  refine ⟨prime_101_mem, fun p ⟨hp, hc⟩ => ?_⟩
  by_contra hlt
  push Not at hlt
  exact lt_101_not_mem p hlt hp hc

/-! ### Sharpness witnesses: `p = 769` (`k = 6`) and `p = 6,227,021,089` (`k = 13`) -/

lemma nextPrime_6 : nextPrime 6 = 7 := by
  apply nextPrime_eq_of_spec (by norm_num) (by omega)
  intro r _ hr
  omega

/-- **First sharpness witness**: `p = 769` is prime, satisfies
`AllFactorialSubtractionsComposite 769`, and achieves equality `769 - 6! = 7^2 = (nextPrime 6)^2`. -/
theorem sharpness_769 :
    Nat.Prime 769 ∧ AllFactorialSubtractionsComposite 769 ∧
    (6 : ℕ).factorial < 769 ∧ 769 - (6 : ℕ).factorial = (nextPrime 6) ^ 2 := by
  refine ⟨by norm_num, ?_, by decide, ?_⟩
  · intro d hd
    rcases exists_lt_of_mem_factorialsLessThanN (k₀ := 7) (by decide) hd with ⟨k, hk, rfl⟩
    interval_cases k
    · exact composite_of_mul (a := 2) (b := 384) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 2) (b := 384) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 13) (b := 59) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 7) (b := 109) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 5) (b := 149) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 11) (b := 59) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 7) (b := 7) (by omega) (by omega) (by decide)
  · rw [nextPrime_6]
    decide

lemma nextPrime_13 : nextPrime 13 = 17 := by
  apply nextPrime_eq_of_spec (by norm_num) (by omega)
  intro r hr hgt
  by_contra hlt
  push Not at hlt
  interval_cases r <;> norm_num at hr

/-- Lucas primality certificate for `p = 6,227,021,089 = 13! + 17^2`,
using `p - 1 = 2^5 · 3^2 · 19 · 31 · 36709` and primitive root witness `a = 34`. -/
theorem prime_6227021089 : Nat.Prime 6227021089 := by
  apply lucas_primality 6227021089 (34 : ZMod 6227021089)
  · exact zmod_pow_eq_one_of_modPowFuel (fuel := 34) (by decide) (by decide)
  · intro q hq hdvd
    have hfac : (6227021089 - 1 : ℕ) = 2 ^ 5 * 3 ^ 2 * 19 * 31 * 36709 := by norm_num
    rw [hfac] at hdvd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 31 ∨ q = 36709 := by
      have h1 := hq.dvd_mul.mp hdvd
      rcases h1 with h1 | h36709
      · rcases hq.dvd_mul.mp h1 with h2 | h31
        · rcases hq.dvd_mul.mp h2 with h3 | h19
          · rcases hq.dvd_mul.mp h3 with h2p | h3p
            · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h2p) |>.resolve_left hq.ne_one)
            · exact Or.inr (Or.inl ((Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow h3p) |>.resolve_left hq.ne_one))
          · exact Or.inr (Or.inr (Or.inl ((Nat.dvd_prime (by norm_num)).mp h19 |>.resolve_left hq.ne_one)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.dvd_prime (by norm_num)).mp h31 |>.resolve_left hq.ne_one))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.dvd_prime (by norm_num)).mp h36709 |>.resolve_left hq.ne_one))))
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_modPowFuel (fuel := 34) (by omega) (by decide) rfl (by decide) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (fuel := 34) (by omega) (by decide) rfl (by decide) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (fuel := 34) (by omega) (by decide) rfl (by decide) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (fuel := 34) (by omega) (by decide) rfl (by decide) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (fuel := 34) (by omega) (by decide) rfl (by decide) (by decide)

/-- **Second sharpness witness**: `p = 6,227,021,089 = 13! + 17^2` is prime, satisfies
`AllFactorialSubtractionsComposite 6227021089`, and achieves equality
`6227021089 - 13! = 17^2 = (nextPrime 13)^2`. -/
theorem sharpness_6227021089 :
    Nat.Prime 6227021089 ∧ AllFactorialSubtractionsComposite 6227021089 ∧
    (13 : ℕ).factorial < 6227021089 ∧ 6227021089 - (13 : ℕ).factorial = (nextPrime 13) ^ 2 := by
  refine ⟨prime_6227021089, ?_, by decide, ?_⟩
  · intro d hd
    rcases exists_lt_of_mem_factorialsLessThanN (k₀ := 14) (by decide) hd with ⟨k, hk, rfl⟩
    interval_cases k
    · exact composite_of_mul (a := 2) (b := 3113510544) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 2) (b := 3113510544) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 7) (b := 889574441) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 41) (b := 151878563) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 5) (b := 1245404213) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 13) (b := 479001613) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 89) (b := 69966521) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 271) (b := 22977919) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 21929) (b := 283961) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 433) (b := 14380273) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 3361) (b := 1851649) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 1181) (b := 5238869) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 47) (b := 122298287) (by omega) (by omega) (by decide)
    · exact composite_of_mul (a := 17) (b := 17) (by omega) (by omega) (by decide)
  · rw [nextPrime_13]
    decide

end Erdos1059

#print axioms Erdos1059.gcd_sub_factorial_eq_one
#print axioms Erdos1059.lt_of_prime_dvd_sub_factorial
#print axioms Erdos1059.nextPrime_sq_le_sub_factorial
#print axioms Erdos1059.factorial_add_nextPrime_sq_le
#print axioms Erdos1059.sq_le_sub_factorial_of_least_prime
#print axioms Erdos1059.not_allFactorialSubtractionsComposite_two
#print axioms Erdos1059.allFactorialSubtractionsNotPrime_two
#print axioms Erdos1059.oeis_discrepancy_iff
#print axioms Erdos1059.prime_101_mem
#print axioms Erdos1059.lt_101_not_mem
#print axioms Erdos1059.least_prime_is_101
#print axioms Erdos1059.sharpness_769
#print axioms Erdos1059.prime_6227021089
#print axioms Erdos1059.sharpness_6227021089
