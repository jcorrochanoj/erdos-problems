import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
Vendored from https://github.com/tunaovul/erdos879-coprime-structure-lean (commit c3da65df00,
Apache-2.0): the definitions of `Statement.lean` and the part of `Proof.lean` that ends with
`struct_of_supply`, verbatim. Changes: the imports, and the prime number theorem part and the
eventual statement are left out.
-/

open Finset Filter

namespace Erdos879CoprimeStructure

/-- An admissible subset of $\{1, \ldots, n\}$: distinct members are pairwise coprime.
(Verbatim from formal-conjectures PR #5302 @ da5f6e92.) -/
def IsAdmissible (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).Pairwise Nat.Coprime

/-- An admissible set whose sum is maximal among all admissible sets for $n$.
(Verbatim from formal-conjectures PR #5302 @ da5f6e92.) -/
def IsOptimal (n : ℕ) (S : Finset ℕ) : Prop :=
  IsAdmissible n S ∧ ∀ T : Finset ℕ, IsAdmissible n T → T.sum id ≤ S.sum id


/- ## Basics -/

lemma cop {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : Nat.Coprime x y :=
  hS.1.2 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy

lemma le_n {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) {x : ℕ} (hx : x ∈ S) : 1 ≤ x ∧ x ≤ n :=
  Finset.mem_Icc.1 (hS.1.1 hx)

/-- Generic exchange: removing `R ⊆ S` and inserting a pairwise coprime family `N` that is
coprime to the rest of `S` cannot increase the sum. -/
lemma exchange {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) (R N : Finset ℕ) (hR : R ⊆ S)
    (hN1 : ∀ x ∈ N, 2 ≤ x ∧ x ≤ n)
    (hN2 : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Nat.Coprime x y)
    (hN3 : ∀ x ∈ N, ∀ s ∈ S, s ∉ R → Nat.Coprime x s) :
    N.sum id ≤ R.sum id := by
  have hdisj : Disjoint (S \ R) N := by
    rw [Finset.disjoint_left]
    intro x hx hxN
    rw [Finset.mem_sdiff] at hx
    have h1 := hN3 x hxN x hx.1 hx.2
    rw [Nat.coprime_self] at h1
    have h2 := (hN1 x hxN).1
    omega
  have hT : IsAdmissible n ((S \ R) ∪ N) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hS.1.1 (Finset.mem_sdiff.mp hx).1
      · rw [Finset.mem_Icc]
        have := hN1 x hx
        omega
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact cop hS (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
      · exact (hN3 y hy x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2).symm
      · exact hN3 x hx y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
      · exact hN2 x hx y hy hxy
  have h1 : ((S \ R) ∪ N).sum id ≤ S.sum id := hS.2 _ hT
  have h3 : ((S \ R) ∪ N).sum id = (S \ R).sum id + N.sum id := Finset.sum_union hdisj
  have h2 : (S \ R).sum id + R.sum id = S.sum id := Finset.sum_sdiff hR
  omega

/-- Every prime `≤ n` divides some element of an optimal set. -/
lemma exists_mem_dvd {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) {l : ℕ} (hl : l.Prime)
    (hln : l ≤ n) : ∃ b ∈ S, l ∣ b := by
  by_contra h
  push Not at h
  have h1 := exchange hS ∅ {l} (Finset.empty_subset _)
    (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨hl.two_le, hln⟩)
    (by
      intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy)
    (by
      intro x hx s hs _
      rw [Finset.mem_singleton] at hx
      subst hx
      exact (Nat.Prime.coprime_iff_not_dvd hl).2 (h s hs))
  simp at h1
  exact hl.ne_zero h1

/- ## Free primes in a window (Lemma 3) -/

lemma primes_Ioc_card (lo hi : ℕ) (h : lo ≤ hi) :
    ((Finset.Ioc lo hi).filter Nat.Prime).card + Nat.primeCounting lo = Nat.primeCounting hi := by
  have hEq : Nat.primesLE hi = (Finset.Ioc lo hi).filter Nat.Prime ∪ Nat.primesLE lo := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hq : q ≤ lo
      · exact Or.inr ⟨hq, h2⟩
      · exact Or.inl ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1.trans h, h2⟩
  have hd : Disjoint ((Finset.Ioc lo hi).filter Nat.Prime) (Nat.primesLE lo) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE] at hq hq'
    omega
  rw [← Nat.primesLE_card_eq_primeCounting lo, ← Nat.primesLE_card_eq_primeCounting hi, hEq,
    Finset.card_union_of_disjoint hd]

/-- The primes of the window `(lo, hi]` that are not elements of `S` inject into the primes
`≤ B` that are equal to `p` or do not divide `a`. -/
lemma nonfree_card_le {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) {a p : ℕ} (ha : a ∈ S)
    (hp : p.Prime) (hpa : p ∣ a) (lo hi B : ℕ) (hhi : hi ≤ n) (hlo : n < (lo + 1) * (lo + 1))
    (hB : ∀ Q m, lo < Q → Q * m ≤ n → m ≤ B) (hpB : p ≤ B) (t : Finset ℕ)
    (ht : ∀ l, l.Prime → l ≤ B → (l = p ∨ ¬ l ∣ a) → l ∈ t) :
    (((Finset.Ioc lo hi).filter Nat.Prime).filter (fun Q => Q ∉ S)).card ≤ t.card := by
  apply Finset.card_le_card_of_forall_subsingleton
    (fun Q l => l.Prime ∧ ∃ b ∈ S, Q ∣ b ∧ l ∣ b)
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hQ
    obtain ⟨⟨⟨hloQ, hQhi⟩, hQp⟩, hQS⟩ := hQ
    obtain ⟨b, hbS, hQb⟩ := exists_mem_dvd hS hQp (hQhi.trans hhi)
    by_cases hba : b = a
    · exact ⟨p, ht p hp hpB (Or.inl rfl), hp, b, hbS, hQb, hba ▸ hpa⟩
    · obtain ⟨m, rfl⟩ := hQb
      have hb := le_n hS hbS
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hb
      have hm1 : m ≠ 1 := by
        rintro rfl
        rw [mul_one] at hbS
        exact hQS hbS
      have hlm := Nat.minFac_prime hm1
      have hmB := hB Q m hloQ hb.2
      refine ⟨m.minFac, ht _ hlm ((Nat.minFac_le (Nat.pos_of_ne_zero hm0)).trans hmB)
        (Or.inr ?_), hlm, Q * m, hbS, dvd_mul_right _ _, (Nat.minFac_dvd m).mul_left Q⟩
      intro hla
      have hc : Nat.gcd (Q * m) a = 1 := cop hS hbS ha hba
      have h1 := Nat.dvd_gcd ((Nat.minFac_dvd m).mul_left Q) hla
      rw [hc] at h1
      exact hlm.one_lt.ne' (Nat.dvd_one.1 h1)
  · intro l _ Q hQ Q' hQ'
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Ioc] at hQ hQ'
    obtain ⟨⟨⟨⟨hloQ, _⟩, hQp⟩, _⟩, hl, b, hbS, hQb, hlb⟩ := hQ
    obtain ⟨⟨⟨⟨hloQ', _⟩, hQp'⟩, _⟩, _, b', hbS', hQb', hlb'⟩ := hQ'
    by_contra hne
    have hbb : b = b' := by
      by_contra hbb
      have hc : Nat.gcd b b' = 1 := cop hS hbS hbS' hbb
      have h1 := Nat.dvd_gcd hlb hlb'
      rw [hc] at h1
      exact hl.one_lt.ne' (Nat.dvd_one.1 h1)
    subst hbb
    have hQQ : Q * Q' ∣ b :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hQp hQp').2 hne) hQb hQb'
    have hb := le_n hS hbS
    have h1 := Nat.le_of_dvd (by omega) hQQ
    have h2 : (lo + 1) * (lo + 1) ≤ Q * Q' := Nat.mul_le_mul hloQ hloQ'
    omega

/-- The free primes of the window `(u n / (v d), n / d]`: primes that are elements of `S`. -/
def freeSet (S : Finset ℕ) (u v n d : ℕ) : Finset ℕ :=
  ((Finset.Ioc (u * n / (v * d)) (n / d)).filter Nat.Prime).filter (fun Q => Q ∈ S)

lemma mem_freeSet {S : Finset ℕ} {u v n d Q : ℕ} (hv : 0 < v) (hd : 0 < d)
    (hQ : Q ∈ freeSet S u v n d) :
    Q.Prime ∧ Q ∈ S ∧ d * Q ≤ n ∧ u * n < v * (d * Q) := by
  simp only [freeSet, Finset.mem_filter, Finset.mem_Ioc] at hQ
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hQ
  refine ⟨h3, h4, ?_, ?_⟩
  · have := (Nat.le_div_iff_mul_le hd).1 h2
    rwa [mul_comm] at this
  · have h5 : u * n < v * d * (u * n / (v * d) + 1) := Nat.lt_mul_div_succ _ (Nat.mul_pos hv hd)
    have h6 : v * d * (u * n / (v * d) + 1) ≤ v * d * Q := Nat.mul_le_mul_left _ h1
    rw [← mul_assoc]
    exact lt_of_lt_of_le h5 h6

/-- Lemma 3 (free primes in a window), with the supply inequality built in. -/
lemma window_free {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) {a p : ℕ} (ha : a ∈ S)
    (hp : p.Prime) (hpa : p ∣ a) (u v d : ℕ) (hu : 0 < u) (huv : u ≤ v) (hd : 0 < d)
    (hd2 : v * v * (d * d) ≤ u * u * n) (hpd : p ≤ d) (t : Finset ℕ)
    (ht : ∀ l, l.Prime → l ≤ v * d / u → (l = p ∨ ¬ l ∣ a) → l ∈ t) (k : ℕ)
    (hsup : t.card + k + Nat.primeCounting (u * n / (v * d)) ≤ Nat.primeCounting (n / d)) :
    k ≤ (freeSet S u v n d).card := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvd : 0 < v * d := Nat.mul_pos hv hd
  have hlohi : u * n / (v * d) ≤ n / d := by
    calc u * n / (v * d) ≤ v * n / (v * d) := Nat.div_le_div_right (Nat.mul_le_mul_right n huv)
      _ = n / d := Nat.mul_div_mul_left n d hv
  have h1 : u * n < v * d * (u * n / (v * d) + 1) := Nat.lt_mul_div_succ _ hvd
  have hcount := primes_Ioc_card _ _ hlohi
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Ioc (u * n / (v * d)) (n / d)).filter Nat.Prime) (fun Q => Q ∈ S)
  have hnon := nonfree_card_le hS ha hp hpa (u * n / (v * d)) (n / d) (v * d / u)
    (Nat.div_le_self _ _) ?_ ?_ ?_ t ht
  · unfold freeSet
    omega
  · -- n < (lo + 1)^2
    by_contra hcon
    push Not at hcon
    have h2 : (u * n) * (u * n) < (v * d * (u * n / (v * d) + 1)) * (v * d * (u * n / (v * d) + 1)) :=
      Nat.mul_lt_mul'' h1 h1
    have h4 : v * v * (d * d) * ((u * n / (v * d) + 1) * (u * n / (v * d) + 1)) ≤ u * u * n * n :=
      Nat.mul_le_mul hd2 hcon
    generalize u * n / (v * d) = lo at h2 h4
    nlinarith
  · intro Q m hloQ hQm
    rw [Nat.le_div_iff_mul_le hu]
    have h2 : m * u * Q < v * d * Q := by
      calc m * u * Q = u * (Q * m) := by ring
        _ ≤ u * n := Nat.mul_le_mul_left u hQm
        _ < v * d * (u * n / (v * d) + 1) := h1
        _ ≤ v * d * Q := Nat.mul_le_mul_left _ hloQ
    exact (Nat.lt_of_mul_lt_mul_right h2).le
  · rw [Nat.le_div_iff_mul_le hu]
    calc p * u ≤ d * v := Nat.mul_le_mul hpd huv
      _ = v * d := mul_comm _ _

/- ## The parametrised theorem -/

/-- Supply inequality for the ratio window `(u/v · n/d, n/d]`, for all `d` with `K d² ≤ n`. -/
def Supply (u v K n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → K * (d * d) ≤ n →
    Nat.primeCounting (v * d / u) + 1 + Nat.primeCounting (u * n / (v * d)) ≤
      Nat.primeCounting (n / d)

lemma pow_ge (s : ℕ) (hs : s.Prime) : ∃ E : ℕ, E ≠ 0 ∧ 11 ≤ s ^ E ∧ (s ^ E = s ∨ s ^ E ≤ 49) := by
  by_cases h : 11 ≤ s
  · exact ⟨1, one_ne_zero, by simpa using h, Or.inl (pow_one s)⟩
  · have h2 := hs.two_le
    have h4 : s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 7 := by
      interval_cases s <;> first | omega | exact absurd hs (by decide)
    rcases h4 with rfl | rfl | rfl | rfl
    · exact ⟨4, by norm_num, by norm_num, Or.inr (by norm_num)⟩
    · exact ⟨3, by norm_num, by norm_num, Or.inr (by norm_num)⟩
    · exact ⟨2, by norm_num, by norm_num, Or.inr (by norm_num)⟩
    · exact ⟨2, by norm_num, by norm_num, Or.inr (by norm_num)⟩

/-- Core of Theorem A: `p` is the least prime factor of `a`, `r > p` another small prime
factor. -/
lemma core {n : ℕ} (hn : 115248 ≤ n) (h1 : Supply 5 9 6 n) (h2 : Supply 12 13 48 n)
    {S : Finset ℕ} (hS : IsOptimal n S) {a : ℕ} (ha : a ∈ S) {p r : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hpa : p ∣ a) (hra : r ∣ a) (hmin : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q)
    (hlt : p < r) (hr2 : r * r ≤ n) : False := by
  have han := le_n hS ha
  have hpr : p ≠ r := hlt.ne
  have hcpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 hpr
  -- primes of `S` are coprime to `a`
  have hfree : ∀ Q : ℕ, Q.Prime → Q ∈ S → Q ≠ a ∧ Nat.Coprime Q a ∧ Q ≠ p ∧ Q ≠ r := by
    intro Q hQ hQS
    have hne : Q ≠ a := by
      rintro rfl
      exact hpr (((Nat.prime_dvd_prime_iff_eq hp hQ).1 hpa).trans
        ((Nat.prime_dvd_prime_iff_eq hr hQ).1 hra).symm)
    have hc := cop hS hQS ha hne
    have hnd := (Nat.Prime.coprime_iff_not_dvd hQ).1 hc
    refine ⟨hne, hc, ?_, ?_⟩
    · rintro rfl
      exact hnd hpa
    · rintro rfl
      exact hnd hra
  obtain ⟨E, hE0, hd11, hdE⟩ := pow_ge p hp
  obtain ⟨F, hF0, hd11', hdF⟩ := pow_ge r hr
  have hpd : p ≤ p ^ E := Nat.le_self_pow hE0 p
  have hrd : r ≤ r ^ F := Nat.le_self_pow hF0 r
  have hpp : p * p ≤ r * r := Nat.mul_le_mul hlt.le hlt.le
  by_cases hB : 6 * (r * r) ≤ n
  · -- Case B
    have hd6 : 6 * (p ^ E * p ^ E) ≤ n := by
      rcases hdE with h | h
      · rw [h]; omega
      · have := Nat.mul_le_mul h h
        omega
    have hd6' : 6 * (r ^ F * r ^ F) ≤ n := by
      rcases hdF with h | h
      · rw [h]; omega
      · have := Nat.mul_le_mul h h
        omega
    have hdpos : 0 < p ^ E := by omega
    have hdpos' : 0 < r ^ F := by omega
    have hF1 : 1 ≤ (freeSet S 5 9 n (p ^ E)).card := by
      refine window_free hS ha hp hpa 5 9 (p ^ E) (by norm_num) (by norm_num) hdpos (by omega) hpd
        (Nat.primesLE (9 * p ^ E / 5)) ?_ 1 ?_
      · intro l hl hlB _
        exact Nat.mem_primesLE.2 ⟨hlB, hl⟩
      · rw [Nat.primesLE_card_eq_primeCounting]
        exact h1 (p ^ E) hdpos hd6
    have hF2 : 2 ≤ (freeSet S 5 9 n (r ^ F)).card := by
      have hpmem : p ∈ Nat.primesLE (9 * r ^ F / 5) := by
        rw [Nat.mem_primesLE]
        refine ⟨?_, hp⟩
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        omega
      refine window_free hS ha hr hra 5 9 (r ^ F) (by norm_num) (by norm_num) hdpos' (by omega) hrd
        ((Nat.primesLE (9 * r ^ F / 5)).erase p) ?_ 2 ?_
      · intro l hl hlB hla
        rw [Finset.mem_erase]
        refine ⟨?_, Nat.mem_primesLE.2 ⟨hlB, hl⟩⟩
        rcases hla with rfl | hla
        · exact hpr.symm
        · rintro rfl
          exact hla hpa
      · have hc1 := Finset.card_erase_of_mem hpmem
        have hc2 := Finset.card_pos.2 ⟨p, hpmem⟩
        rw [Nat.primesLE_card_eq_primeCounting] at hc1 hc2
        have := h1 (r ^ F) hdpos' hd6'
        omega
    obtain ⟨Q, hQF⟩ := Finset.card_pos.1 hF1
    have hF3 : 0 < ((freeSet S 5 9 n (r ^ F)).erase Q).card := by
      have := Finset.pred_card_le_card_erase (s := freeSet S 5 9 n (r ^ F)) (a := Q)
      omega
    obtain ⟨Q', hQ'F⟩ := Finset.card_pos.1 hF3
    rw [Finset.mem_erase] at hQ'F
    obtain ⟨hQQ', hQ'F⟩ := hQ'F
    obtain ⟨hQp, hQS, hQn, hQgain⟩ := mem_freeSet (by norm_num) hdpos hQF
    obtain ⟨hQp', hQS', hQn', hQgain'⟩ := mem_freeSet (by norm_num) hdpos' hQ'F
    obtain ⟨hQa, hQca, hQnp, hQnr⟩ := hfree Q hQp hQS
    obtain ⟨hQa', hQca', hQnp', hQnr'⟩ := hfree Q' hQp' hQS'
    have hcop : Nat.Coprime (p ^ E * Q) (r ^ F * Q') := by
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      refine ⟨⟨Nat.Coprime.pow E F hcpr, ?_⟩, ?_, ?_⟩
      · exact Nat.Coprime.pow_left E ((Nat.coprime_primes hp hQp').2 (Ne.symm hQnp'))
      · exact Nat.Coprime.pow_right F ((Nat.coprime_primes hQp hr).2 hQnr)
      · exact (Nat.coprime_primes hQp hQp').2 (Ne.symm hQQ')
    have h11 : 11 * Q ≤ p ^ E * Q := Nat.mul_le_mul_right Q hd11
    have h11' : 11 * Q' ≤ r ^ F * Q' := Nat.mul_le_mul_right Q' hd11'
    have hQ2 := hQp.two_le
    have hQ2' := hQp'.two_le
    have hne : p ^ E * Q ≠ r ^ F * Q' := by
      intro h
      rw [h, Nat.coprime_self] at hcop
      omega
    have hex := exchange hS {a, Q, Q'} {p ^ E * Q, r ^ F * Q'}
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hQS
        · exact hQS')
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega)
      (by
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hcop
        · exact hcop.symm
        · exact absurd rfl hxy)
      (by
        intro x hx s hs hsR
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hsR
        obtain ⟨hsa, hsQ, hsQ'⟩ := hsR
        have hcs := cop hS ha hs (Ne.symm hsa)
        rcases hx with rfl | rfl
        · rw [Nat.coprime_mul_iff_left]
          exact ⟨Nat.Coprime.pow_left E (Nat.Coprime.coprime_dvd_left hpa hcs),
            cop hS hQS hs (Ne.symm hsQ)⟩
        · rw [Nat.coprime_mul_iff_left]
          exact ⟨Nat.Coprime.pow_left F (Nat.Coprime.coprime_dvd_left hra hcs),
            cop hS hQS' hs (Ne.symm hsQ')⟩)
    have hsumN : ({p ^ E * Q, r ^ F * Q'} : Finset ℕ).sum id = p ^ E * Q + r ^ F * Q' := by
      rw [Finset.sum_pair hne]
      rfl
    have hsumR : ({a, Q, Q'} : Finset ℕ).sum id = a + (Q + Q') := by
      rw [Finset.sum_insert (by simp [Ne.symm hQa, Ne.symm hQa']), Finset.sum_pair (Ne.symm hQQ')]
      rfl
    rw [hsumN, hsumR] at hex
    omega
  · -- Case A
    push Not at hB
    have hdpos : 0 < p ^ E := by omega
    by_cases hA : 48 * (p ^ E * p ^ E) ≤ n
    · -- Case A1
      have hF1 : 1 ≤ (freeSet S 12 13 n (p ^ E)).card := by
        refine window_free hS ha hp hpa 12 13 (p ^ E) (by norm_num) (by norm_num) hdpos (by omega)
          hpd (Nat.primesLE (13 * p ^ E / 12)) ?_ 1 ?_
        · intro l hl hlB _
          exact Nat.mem_primesLE.2 ⟨hlB, hl⟩
        · rw [Nat.primesLE_card_eq_primeCounting]
          exact h2 (p ^ E) hdpos hA
      obtain ⟨Q, hQF⟩ := Finset.card_pos.1 hF1
      obtain ⟨hQp, hQS, hQn, hQgain⟩ := mem_freeSet (by norm_num) hdpos hQF
      obtain ⟨hQa, hQca, hQnp, hQnr⟩ := hfree Q hQp hQS
      have hcop : Nat.Coprime (p ^ E * Q) (r * r) := by
        have hc1 : Nat.Coprime (p ^ E * Q) r := by
          rw [Nat.coprime_mul_iff_left]
          exact ⟨Nat.Coprime.pow_left E hcpr, (Nat.coprime_primes hQp hr).2 hQnr⟩
        rw [Nat.coprime_mul_iff_right]
        exact ⟨hc1, hc1⟩
      have h11 : 11 * Q ≤ p ^ E * Q := Nat.mul_le_mul_right Q hd11
      have hQ2 := hQp.two_le
      have hr4 : 2 * 2 ≤ r * r := Nat.mul_le_mul hr.two_le hr.two_le
      have hne : p ^ E * Q ≠ r * r := by
        intro h
        rw [h, Nat.coprime_self] at hcop
        omega
      have hex := exchange hS {a, Q} {p ^ E * Q, r * r}
        (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha
          · exact hQS)
        (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> omega)
        (by
          intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hcop
          · exact hcop.symm
          · exact absurd rfl hxy)
        (by
          intro x hx s hs hsR
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hsR
          obtain ⟨hsa, hsQ⟩ := hsR
          have hcs := cop hS ha hs (Ne.symm hsa)
          rcases hx with rfl | rfl
          · rw [Nat.coprime_mul_iff_left]
            exact ⟨Nat.Coprime.pow_left E (Nat.Coprime.coprime_dvd_left hpa hcs),
              cop hS hQS hs (Ne.symm hsQ)⟩
          · rw [Nat.coprime_mul_iff_left]
            exact ⟨Nat.Coprime.coprime_dvd_left hra hcs, Nat.Coprime.coprime_dvd_left hra hcs⟩)
      have hsumN : ({p ^ E * Q, r * r} : Finset ℕ).sum id = p ^ E * Q + r * r := by
        rw [Finset.sum_pair hne]
        rfl
      have hsumR : ({a, Q} : Finset ℕ).sum id = a + Q := by
        rw [Finset.sum_pair (Ne.symm hQa)]
        rfl
      rw [hsumN, hsumR] at hex
      omega
    · -- Case A2
      push Not at hA
      have hdp : p ^ E = p := by
        rcases hdE with h | h
        · exact h
        · have := Nat.mul_le_mul h h
          omega
      rw [hdp] at hA
      obtain ⟨m, hm⟩ : p * r ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcpr hpa hra
      have hp2 := hp.two_le
      have hr2' := hr.two_le
      by_cases hm1 : m = 1
      · -- a = p r: replace it by p², r²
        rw [hm1, mul_one] at hm
        have hcop : Nat.Coprime (p * p) (r * r) := by
          rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
          exact ⟨⟨hcpr, hcpr⟩, ⟨hcpr, hcpr⟩⟩
        have hp4 : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have hr4 : 2 * 2 ≤ r * r := Nat.mul_le_mul hr2' hr2'
        have hne : p * p ≠ r * r := by
          intro h
          rw [h, Nat.coprime_self] at hcop
          omega
        have hex := exchange hS {a} {p * p, r * r}
          (by
            intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            exact ha)
          (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> omega)
          (by
            intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy
            · exact hcop
            · exact hcop.symm
            · exact absurd rfl hxy)
          (by
            intro x hx s hs hsR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hsR
            have hcs := cop hS ha hs (Ne.symm hsR)
            rcases hx with rfl | rfl
            · rw [Nat.coprime_mul_iff_left]
              exact ⟨Nat.Coprime.coprime_dvd_left hpa hcs, Nat.Coprime.coprime_dvd_left hpa hcs⟩
            · rw [Nat.coprime_mul_iff_left]
              exact ⟨Nat.Coprime.coprime_dvd_left hra hcs, Nat.Coprime.coprime_dvd_left hra hcs⟩)
        have hsumN : ({p * p, r * r} : Finset ℕ).sum id = p * p + r * r := by
          rw [Finset.sum_pair hne]
          rfl
        rw [hsumN, Finset.sum_singleton, id, hm] at hex
        have : p * r < r * r := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        omega
      · -- a = p r m with m ≥ p
        have hm0 : m ≠ 0 := by
          rintro rfl
          omega
        have hq := Nat.minFac_prime hm1
        have hqa : m.minFac ∣ a := by
          rw [hm]
          exact (Nat.minFac_dvd m).mul_left _
        have hpm : p ≤ m := (hmin _ hq hqa).trans (Nat.minFac_le (Nat.pos_of_ne_zero hm0))
        have hx : p * r * p ≤ n := by
          calc p * r * p ≤ p * r * m := Nat.mul_le_mul_left _ hpm
            _ = a := hm.symm
            _ ≤ n := han.2
        have h3 : n * n * n < (48 * (p * p)) * (48 * (p * p)) * (6 * (r * r)) :=
          Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hA hA) hB
        have h4 : (p * r * p) * (p * r * p) ≤ n * n := Nat.mul_le_mul hx hx
        have h5 : 115248 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn
        nlinarith

/-- **Theorem A (parametrised).** For `n ≥ 115248`, under the two supply inequalities, no
element of an optimal set is divisible by two distinct primes with square at most `n`. -/
theorem struct_of_supply {n : ℕ} (hn : 115248 ≤ n) (h1 : Supply 5 9 6 n)
    (h2 : Supply 12 13 48 n) (S : Finset ℕ) (hS : IsOptimal n S) (a : ℕ) (ha : a ∈ S)
    (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hpa : p ∣ a) (hra : r ∣ a) :
    ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n) := by
  rintro ⟨hp2, hr2⟩
  rw [pow_two] at hp2 hr2
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.dvd_one.1 hpa)
  have hq := Nat.minFac_prime ha1
  have hqa := Nat.minFac_dvd a
  have hmin : ∀ q : ℕ, q.Prime → q ∣ a → a.minFac ≤ q := fun q hq' hqa' =>
    Nat.minFac_le_of_dvd hq'.two_le hqa'
  have hqp := hmin p hp hpa
  have hqr := hmin r hr hra
  by_cases h : a.minFac = p
  · exact core hn h1 h2 hS ha hq hr hqa hra hmin (by omega) hr2
  · exact core hn h1 h2 hS ha hq hp hqa hpa hmin (by omega) hp2

end Erdos879CoprimeStructure
