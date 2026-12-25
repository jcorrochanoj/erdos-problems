import Puente.StructOfSupply
import Erdos879Small

/-!
# Bridge to all `n ≥ 1`

* `strong_finset`: the Mathlib-free `Strong n` gives the statement about `Finset`s.
* `structure_small`: the strong structure for `1 ≤ n ≤ 200000`, unconditional.
* `structure_all`: the strong structure for every `n ≥ 1`, from the two explicit inequalities
  `Tail1`, `Tail2` for the prime-counting function. These two are hypotheses: they are NOT proved
  in Lean (see the README for how they are established).
-/

namespace Erdos879Bridge

open Erdos879CoprimeStructure

/-- The strong structure at `n`, in the wording of `Erdos879CoprimeStructure.statement`. -/
def StructureAt (n : ℕ) : Prop :=
  ∀ S : Finset ℕ, IsOptimal n S →
    ∀ a ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p ≠ r → p ∣ a → r ∣ a → ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n)

lemma isPrime_iff (p : ℕ) : Erdos879Small.IsPrime p ↔ p.Prime :=
  Nat.prime_def.symm

lemma admissible_toFinset {n : ℕ} {T : List ℕ} (hT : Erdos879Small.Admissible n T) :
    IsAdmissible n T.toFinset ∧ T.toFinset.sum id = T.sum := by
  have hnd : T.Nodup := hT.2.imp (fun h => h.1)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_Icc.2 (hT.1 x hx)
  · intro x hx y hy hxy
    rw [Finset.mem_coe, List.mem_toFinset] at hx hy
    rcases Erdos879Small.pairwise_or hT.2 x hx y hy hxy with h | h
    · exact h.2
    · exact h.2.symm
  · rw [List.sum_toFinset _ hnd, List.map_id]

lemma optimal_toList {n : ℕ} {S : Finset ℕ} (hS : IsOptimal n S) :
    Erdos879Small.Optimal n S.toList := by
  have hsum : S.toList.sum = S.sum id := by
    rw [← Finset.sum_map_toList, List.map_id]
  refine ⟨⟨fun x hx => Finset.mem_Icc.1 (hS.1.1 (Finset.mem_toList.1 hx)), ?_⟩, ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList S)
    intro x y hx hy hxy
    exact ⟨hxy, cop hS (Finset.mem_toList.1 hx) (Finset.mem_toList.1 hy) hxy⟩
  · intro T hT
    obtain ⟨h1, h2⟩ := admissible_toFinset hT
    rw [hsum, ← h2]
    exact hS.2 _ h1

theorem strong_finset {n : ℕ} (h : Erdos879Small.Strong n) : StructureAt n := by
  intro S hS a ha p r hp hr hpr hpa hra
  exact h S.toList (optimal_toList hS) a (Finset.mem_toList.2 ha) p r
    ((isPrime_iff p).2 hp) ((isPrime_iff r).2 hr) hpr hpa hra

/-- **Unconditional**: the strong structure for every `1 ≤ n ≤ 200000`. -/
theorem structure_small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 200000) : StructureAt n :=
  strong_finset (Erdos879Small.strong_small n h1 h2)

/-- First explicit inequality for the tail (natural-number divisions). -/
def Tail1 : Prop := ∀ Y : ℕ, 1095 ≤ Y →
  Nat.primeCounting (3 * Y / 10) + 1 + Nat.primeCounting ((5 * Y + 4) / 9) ≤ Nat.primeCounting Y

/-- Second explicit inequality for the tail (natural-number divisions). -/
def Tail2 : Prop := ∀ Y : ℕ, 3098 ≤ Y →
  Nat.primeCounting (13 * Y / 576) + 1 + Nat.primeCounting ((12 * Y + 11) / 13) ≤
    Nat.primeCounting Y

/-- `Supply` at `n` from a one-variable inequality at `Y = ⌊n / d⌋`. -/
lemma supply_of_tail {u v K n Y0 : ℕ} (hu : 0 < u) (hv : 0 < v) (hY0 : Y0 * Y0 ≤ K * n)
    (h : ∀ Y, Y0 ≤ Y → Nat.primeCounting (v * Y / (u * K)) + 1 +
      Nat.primeCounting ((u * Y + (u - 1)) / v) ≤ Nat.primeCounting Y) (hK : 0 < K) :
    Supply u v K n := by
  intro d hd hdn
  have hKd : K * d ≤ n / d := by
    rw [Nat.le_div_iff_mul_le hd, mul_assoc]; exact hdn
  have hlt : n < d * (n / d + 1) := Nat.lt_mul_div_succ n hd
  have hY : Y0 ≤ n / d := by
    by_contra hc
    push Not at hc
    have h1 : n < d * Y0 := lt_of_lt_of_le hlt (Nat.mul_le_mul_left d hc)
    have h2 : K * n * n < Y0 * Y0 * n := by
      have h3 : K * (n * n) < K * ((d * Y0) * (d * Y0)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' h1 h1) hK
      have h4 : K * (d * d) * (Y0 * Y0) ≤ n * (Y0 * Y0) := Nat.mul_le_mul_right _ hdn
      nlinarith
    have h5 : Y0 * Y0 * n ≤ K * n * n := Nat.mul_le_mul_right n hY0
    omega
  have h1 : v * d / u ≤ v * (n / d) / (u * K) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hu hK)]
    calc v * d / u * (u * K) = v * d / u * u * K := by ring
      _ ≤ v * d * K := Nat.mul_le_mul_right K (Nat.div_mul_le_self _ _)
      _ = v * (K * d) := by ring
      _ ≤ v * (n / d) := Nat.mul_le_mul_left v hKd
  have h2 : u * n / (v * d) ≤ (u * (n / d) + (u - 1)) / v := by
    rw [Nat.le_div_iff_mul_le hv]
    have h3 : u * n / (v * d) * (v * d) ≤ u * n := Nat.div_mul_le_self _ _
    have h4 : u * n < u * (d * (n / d + 1)) := Nat.mul_lt_mul_of_pos_left hlt hu
    have h5 : u * n / (v * d) * v < u * (n / d + 1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc u * n / (v * d) * v * d = u * n / (v * d) * (v * d) := by ring
        _ < u * (d * (n / d + 1)) := lt_of_le_of_lt h3 h4
        _ = u * (n / d + 1) * d := by ring
    rw [Nat.mul_add, Nat.mul_one] at h5
    omega
  calc _ ≤ Nat.primeCounting (v * (n / d) / (u * K)) + 1 +
        Nat.primeCounting ((u * (n / d) + (u - 1)) / v) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.monotone_primeCounting h1) 1)
          (Nat.monotone_primeCounting h2)
    _ ≤ _ := h _ hY

/-- **The strong structure for every `n ≥ 1`, given `Tail1` and `Tail2`.** -/
theorem structure_all (hT1 : Tail1) (hT2 : Tail2) (n : ℕ) (hn : 1 ≤ n) : StructureAt n := by
  by_cases h : n ≤ 200000
  · exact structure_small n hn h
  · have h1 : Supply 5 9 6 n := by
      refine supply_of_tail (Y0 := 1095) (by norm_num) (by norm_num) (by omega) ?_ (by norm_num)
      intro Y hY
      have h3 : 9 * Y / (5 * 6) = 3 * Y / 10 := by omega
      rw [h3]
      exact hT1 Y hY
    have h2 : Supply 12 13 48 n := by
      refine supply_of_tail (Y0 := 3098) (by norm_num) (by norm_num) (by omega) ?_ (by norm_num)
      intro Y hY
      exact hT2 Y hY
    exact fun S hS a ha p r hp hr hpr hpa hra =>
      struct_of_supply (by omega) h1 h2 S hS a ha p r hp hr hpr hpa hra

end Erdos879Bridge

#print axioms Erdos879Bridge.structure_small
#print axioms Erdos879Bridge.structure_all
