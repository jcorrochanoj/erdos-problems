import Erdos879Small.Basic

/-!
# Soundness: a valid certificate for `[A, B]` proves `Strong n` for every `A ≤ n ≤ B`

Weak duality. Give each prime `p ≤ n` a weight `W p` with `x ≤ ∑_{p ∣ x} W p` for `2 ≤ x ≤ n`.
Pairwise coprimality makes every prime count at most once, so every admissible sum is at most
`1 + ∑ W p`, and at most `1 + ∑ W p - slack a` if the set contains `a`. The certificate exhibits
an admissible set whose sum exceeds this bound for every `a` with two small prime factors.
-/

namespace Erdos879Small

/-! ## Primes and coprimality -/

theorem IsPrime.two_le {p : Nat} (h : IsPrime p) : 2 ≤ p := h.1

theorem IsPrime.coprime {p x : Nat} (hp : IsPrime p) (h : ¬ p ∣ x) : Nat.Coprime p x := by
  rcases hp.2 _ (Nat.gcd_dvd_left p x) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p x) h

theorem IsPrime.not_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ≠ q) : ¬ p ∣ q := by
  intro hd
  rcases hq.2 p hd with h1 | h1
  · have := hp.1; omega
  · exact h h1

theorem IsPrime.coprime' {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ≠ q) :
    Nat.Coprime p q := hp.coprime (hp.not_dvd hq h)

theorem exists_prime_dvd : ∀ x : Nat, 2 ≤ x → ∃ q, IsPrime q ∧ q ∣ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases h : IsPrime x
    · exact ⟨x, h, Nat.dvd_refl x⟩
    · have : ∃ d, d ∣ x ∧ d ≠ 1 ∧ d ≠ x := by
        apply Classical.byContradiction
        intro hc
        apply h
        refine ⟨hx, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro hd'
        exact hc ⟨d, hd, fun e => hd' (Or.inl e), fun e => hd' (Or.inr e)⟩
      obtain ⟨d, hd, h1, h2⟩ := this
      have hle := Nat.le_of_dvd (by omega) hd
      have h0 : d ≠ 0 := by
        rintro rfl
        have := Nat.eq_zero_of_zero_dvd hd
        omega
      obtain ⟨q, hq, hqd⟩ := ih d (by omega) (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

/-- Split off the full power of `p`. -/
theorem split_pow (p : Nat) (hp : 2 ≤ p) :
    ∀ x : Nat, 1 ≤ x → ∃ k t, x = p ^ k * t ∧ ¬ p ∣ t := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases h : p ∣ x
    · obtain ⟨y, rfl⟩ := h
      have hy : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with rfl | h
        · simp at hx
        · exact h
      have hlt : y < p * y := by
        have := Nat.mul_le_mul_right y hp
        omega
      obtain ⟨k, t, h1, h2⟩ := ih y hlt hy
      exact ⟨k + 1, t, by rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc, ← h1], h2⟩
    · exact ⟨0, x, by simp, h⟩

/-! ## Sums over lists -/

theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := sum_map_le f g l (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: l => by
    have h2 := sum_map_add f g l
    simp only [List.map_cons, List.sum_cons]
    omega

theorem le_sum_map {α : Type} (f : α → Nat) :
    ∀ (l : List α) (x : α), x ∈ l → f x ≤ (l.map f).sum
  | y :: l, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum_map f l x h
      omega

theorem two_le_sum_map {α : Type} (f : α → Nat) :
    ∀ (l : List α) (x y : α), x ∈ l → y ∈ l → x ≠ y → f x + f y ≤ (l.map f).sum
  | z :: l, x, y, hx, hy, hne => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with hx1 | hx1 <;> rcases List.mem_cons.1 hy with hy1 | hy1
    · exact absurd (hx1.trans hy1.symm) hne
    · have := le_sum_map f l y hy1
      subst hx1; omega
    · have := le_sum_map f l x hx1
      subst hy1; omega
    · have := two_le_sum_map f l x y hx1 hy1 hne
      omega

/-- Pointwise domination with extra slack `k` at one member. -/
theorem sum_map_le_slack {α : Type} (f g : α → Nat) (k : Nat) :
    ∀ (l : List α) (a : α), (∀ x ∈ l, f x ≤ g x) → a ∈ l → f a + k ≤ g a →
      (l.map f).sum + k ≤ (l.map g).sum
  | x :: l, a, h, ha, hk => by
    have h1 := h x (by simp)
    have h2 := sum_map_le f g l (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := sum_map_le_slack f g k l a (fun y hy => h y (by simp [hy])) ha hk
      omega

/-- A property shared by at most one member of `S` contributes its weight at most once. -/
theorem sum_ite_le (P : Nat → Prop) [DecidablePred P] (w : Nat) :
    ∀ S : List Nat, S.Pairwise (fun x y => ¬ (P x ∧ P y)) →
      (S.map (fun x => if P x then w else 0)).sum ≤ w
  | [], _ => by simp
  | x :: S, h => by
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : P x
    · have h0 : (S.map (fun x => if P x then w else 0)).sum ≤ (S.map (fun _ => 0)).sum := by
        apply sum_map_le
        intro y hy
        have : ¬ P y := fun hy' => h.1 y hy ⟨hx, hy'⟩
        simp [this]
      have h1 : (S.map (fun _ => 0)).sum = 0 := by
        clear h h0
        induction S with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
      simp only [hx, ite_true]
      omega
    · have := sum_ite_le P w S h.2
      simp only [hx, ite_false]
      omega

/-- The weight that the family `I` gives to `x`. -/
def cover {ι : Type} (I : List ι) (pr wt : ι → Nat) (x : Nat) : Nat :=
  (I.map (fun i => if pr i ∣ x then wt i else 0)).sum

/-- Double counting: over a pairwise coprime `S`, each prime is used at most once. -/
theorem sum_cover_le {ι : Type} (pr wt : ι → Nat) (S : List Nat)
    (hS : S.Pairwise (fun x y => x ≠ y ∧ Nat.Coprime x y)) :
    ∀ I : List ι, (∀ i ∈ I, 2 ≤ pr i) → (S.map (cover I pr wt)).sum ≤ (I.map wt).sum
  | [], _ => by
    have : ∀ l : List Nat, (l.map (cover ([] : List ι) pr wt)).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
    simp [this]
  | i :: I, h => by
    have h1 := sum_cover_le pr wt S hS I (fun j hj => h j (by simp [hj]))
    have h2 := sum_ite_le (fun x => pr i ∣ x) (wt i) S (hS.imp (by
      rintro x y ⟨_, hc⟩ ⟨hx, hy⟩
      have h3 := Nat.dvd_gcd hx hy
      rw [Nat.Coprime] at hc
      rw [hc] at h3
      have h4 := Nat.dvd_one.1 h3
      have h5 := h i (by simp)
      omega))
    have h3 : (S.map (cover (i :: I) pr wt)).sum =
        (S.map (fun x => if pr i ∣ x then wt i else 0)).sum + (S.map (cover I pr wt)).sum := by
      rw [← sum_map_add]
      rfl
    simp only [List.map_cons, List.sum_cons]
    omega

theorem le_cover {ι : Type} (I : List ι) (pr wt : ι → Nat) (x : Nat) (i : ι) (hi : i ∈ I)
    (hd : pr i ∣ x) : wt i ≤ cover I pr wt x := by
  have := le_sum_map (fun i => if pr i ∣ x then wt i else 0) I i hi
  simpa [hd, cover] using this

theorem two_le_cover {ι : Type} (I : List ι) (pr wt : ι → Nat) (x : Nat) (i j : ι) (hi : i ∈ I)
    (hj : j ∈ I) (hne : i ≠ j) (hd : pr i ∣ x) (hd' : pr j ∣ x) :
    wt i + wt j ≤ cover I pr wt x := by
  have := two_le_sum_map (fun i => if pr i ∣ x then wt i else 0) I i j hi hj hne
  simpa [hd, hd', cover] using this

/-! ## Bonuses -/

/-- Total bonus of `q`. -/
def bonus (bs : List (Nat × Nat)) (q : Nat) : Nat :=
  (bs.map (fun x => if x.1 = q then x.2 else 0)).sum

theorem sum_bonus_le (L : List Nat) (hL : L.Pairwise (· ≠ ·)) :
    ∀ bs : List (Nat × Nat), (L.map (bonus bs)).sum ≤ (bs.map Prod.snd).sum
  | [] => by
    have : ∀ l : List Nat, (l.map (bonus [])).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
    simp [this]
  | b :: bs => by
    have h1 := sum_bonus_le L hL bs
    have h2 := sum_ite_le (fun q => b.1 = q) b.2 L (hL.imp (by
      rintro x y hne ⟨hx, hy⟩
      exact hne (hx.symm.trans hy)))
    have h3 : (L.map (bonus (b :: bs))).sum =
        (L.map (fun q => if b.1 = q then b.2 else 0)).sum + (L.map (bonus bs)).sum := by
      rw [← sum_map_add]
      rfl
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Removing the members of `qs` from a duplicate-free list costs at most `∑ qs`. -/
theorem sum_le_filter (L : List Nat) (hL : L.Pairwise (· ≠ ·)) :
    ∀ qs : List Nat, L.sum ≤ (L.filter (fun q => !qs.contains q)).sum + qs.sum := by
  intro qs
  have h1 : L.sum ≤ (L.filter (fun q => !qs.contains q)).sum +
      (L.map (fun q => if q ∈ qs then q else 0)).sum := by
    clear hL
    induction L with
    | nil => simp
    | cons x L ih =>
      by_cases hx : x ∈ qs
      · simp [hx] at ih ⊢; omega
      · simp [hx] at ih ⊢; omega
  have h2 : (L.map (fun q => if q ∈ qs then q else 0)).sum ≤ qs.sum := by
    clear h1
    induction qs with
    | nil =>
      have : ∀ l : List Nat, (l.map (fun q => if q ∈ ([] : List Nat) then q else 0)).sum = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; simp
      rw [this]; omega
    | cons y qs ih =>
      have h3 := sum_ite_le (fun q => y = q) y L (hL.imp (by
        rintro a b hne ⟨ha, hb⟩
        exact hne (ha.symm.trans hb)))
      have h4 : (L.map (fun q => if q ∈ y :: qs then q else 0)).sum ≤
          (L.map (fun q => (if y = q then y else 0) + (if q ∈ qs then q else 0))).sum := by
        apply sum_map_le
        intro q _
        by_cases h5 : y = q
        · subst h5; simp
        · have : q ≠ y := fun h => h5 h.symm
          simp [h5, this]
      rw [sum_map_add] at h4
      simp only [List.sum_cons]
      omega
  omega

/-! ## Unfolding the checker -/

theorem maxPow_spec (p n : Nat) : ∀ f e, (∃ k, maxPow p n f e = e * p ^ k) ∧
    (e ≤ n → maxPow p n f e ≤ n)
  | 0, e => ⟨⟨0, by simp [maxPow]⟩, fun h => h⟩
  | f + 1, e => by
    unfold maxPow
    cases h : Nat.ble (e * p) n
    · exact ⟨⟨0, by simp⟩, fun h => h⟩
    · obtain ⟨⟨k, hk⟩, h2⟩ := maxPow_spec p n f (e * p)
      refine ⟨⟨k + 1, ?_⟩, fun _ => h2 (Nat.ble_eq ▸ h)⟩
      simp only [Bool.cond_true, hk, Nat.pow_succ]
      rw [Nat.mul_assoc, Nat.mul_comm p]

theorem prevFree_spec (s : Nat) (rows : List Row) (bs : List (Nat × Nat)) (q : Nat) (hs : s < q)
    (hq : skip rows bs q = false) : ∀ f y, q ≤ y → q ≤ prevFree s rows bs f y
  | 0, _, h => h
  | f + 1, y, h => by
    unfold prevFree
    cases h1 : Nat.ble y s
    · cases h2 : skip rows bs y
      · exact h
      · have : q ≠ y := by
          rintro rfl
          rw [hq] at h2
          exact absurd h2 (by decide)
        exact prevFree_spec s rows bs q hs hq f (y - 1) (by omega)
    · have : y ≤ s := Nat.ble_eq ▸ h1
      omega

theorem dualOK_spec (B s : Nat) (rows : List Row) (bs : List (Nat × Nat)) (p w : Nat)
    (hrow : ∀ r ∈ rows, 2 ≤ r.p ∧ r.p ≤ s) :
    ∀ f e, dualOK B s rows bs p w f e = true → ∀ k, e * p ^ k ≤ B →
      e * p ^ k ≤ w ∧ ∀ q, IsPrime q → s < q → e * p ^ k * q ≤ B →
        e * p ^ k * q ≤ w + (q + bonus bs q)
  | 0, _, h => by simp [dualOK] at h
  | f + 1, e, h => by
    intro k hk
    unfold dualOK at h
    by_cases hp : 1 ≤ p
    · have he : e ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right e (Nat.pow_pos hp)) hk
      have he' : Nat.ble e B = true := by rw [Nat.ble_eq]; exact he
      rw [he', Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases k with
      | succ k =>
        have h5 := dualOK_spec B s rows bs p w hrow f (e * p) h4 k
        have h6 : e * p * p ^ k = e * p ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm p]
        rw [h6] at h5
        exact h5 hk
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one] at hk ⊢
        refine ⟨h1, fun q hq hsq hqB => ?_⟩
        by_cases hb : ∃ x ∈ bs, x.1 = q
        · obtain ⟨x, hx, rfl⟩ := hb
          have h5 := h3 x hx
          have h6 : x.2 ≤ bonus bs x.1 := by
            have := le_sum_map (fun y : Nat × Nat => if y.1 = x.1 then y.2 else 0) bs x hx
            simpa [bonus] using this
          have h7 : Nat.ble (e * x.1) B = true := by rw [Nat.ble_eq]; exact hqB
          rw [h7] at h5
          simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at h5
          omega
        · have hskip : skip rows bs q = false := by
            unfold skip
            rw [Bool.or_eq_false_iff]
            constructor
            · rw [List.any_eq_false]
              intro r hr h5
              have h5 := Nat.eq_of_beq_eq_true h5
              have := hrow r hr
              rcases hq.2 r.p (Nat.dvd_of_mod_eq_zero h5) with h6 | h6 <;> omega
            · rw [List.any_eq_false]
              intro x hx h5
              exact hb ⟨x, hx, Nat.eq_of_beq_eq_true h5⟩
          by_cases he0 : e = 0
          · subst he0; simp
          · have hqy : q ≤ B / e := by
              rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
              exact hqB
            have h5 := prevFree_spec s rows bs q hsq hskip 400 _ hqy
            have h6 := Nat.le_trans (Nat.mul_le_mul_left (e - 1) h5) h2
            have h7 : e * q = (e - 1) * q + q := by
              obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
              rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
            omega
    · have hp0 : p = 0 := by omega
      subst hp0
      cases k with
      | succ k =>
        simp [Nat.pow_succ]
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one] at hk ⊢
        have he' : Nat.ble e B = true := by rw [Nat.ble_eq]; exact hk
        rw [he', Bool.cond_true] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨_, h4⟩ := h
        exfalso
        clear he' hk
        have : ∀ g, dualOK B s rows bs 0 w g 0 = false := by
          intro g
          induction g with
          | zero => rfl
          | succ g ih =>
            unfold dualOK
            have : Nat.ble 0 B = true := by rw [Nat.ble_eq]; omega
            rw [this, Bool.cond_true, Nat.zero_mul, ih, Bool.and_false]
        rw [Nat.mul_zero, this] at h4
        exact absurd h4 (by decide)

theorem pairsOK_pairwise (f : Row → Row → Bool) :
    ∀ l, pairsOK f l = true → l.Pairwise (fun r t => f r t = true)
  | [], _ => List.Pairwise.nil
  | r :: l, h => by
    simp only [pairsOK, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, pairsOK_pairwise f l h.2⟩

theorem pairwise_or {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y ∨ R y x
  | z :: l, h, x, hx, y, hy, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with hx1 | hx1 <;> rcases List.mem_cons.1 hy with hy1 | hy1
    · exact absurd (hx1.trans hy1.symm) hne
    · subst hx1; exact Or.inl (h.1 y hy1)
    · subst hy1; exact Or.inr (h.1 x hx1)
    · exact pairwise_or h.2 x hx1 y hy1 hne

/-! ## The theorem -/

/-- `P` is the list of all primes `≤ M`, without repetition. -/
def PrimeList (P : List Nat) (M : Nat) : Prop :=
  P.Pairwise (· ≠ ·) ∧ ∀ p, p ∈ P ↔ IsPrime p ∧ p ≤ M

open Classical in
/-- The large primes `≤ n`. -/
noncomputable def large (s n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun q => decide (IsPrime q ∧ s < q))

theorem mem_large {s n q : Nat} : q ∈ large s n ↔ q ≤ n ∧ IsPrime q ∧ s < q := by
  simp [large, List.mem_filter, Nat.lt_succ_iff]

theorem large_ne (s n : Nat) : (large s n).Pairwise (· ≠ ·) :=
  List.Pairwise.filter _ (List.nodup_range)

/-- **A valid certificate for `[A, B]` proves the strong structure for every `n` in `[A, B]`.** -/
theorem strong_of_check {P : List Nat} {M : Nat} (hP : PrimeList P M) (c : Cert)
    (hc : c.check P M = true) {n : Nat} (hAn : c.A ≤ n) (hnB : n ≤ c.B) : Strong n := by
  unfold Cert.check at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA1, hsA⟩, hBs⟩, hsM⟩, hrows⟩, hrowOK⟩, hdual⟩, hgap⟩, hpairs⟩ := hc
  rw [List.all_eq_true] at hrowOK hdual
  have hpairs := pairsOK_pairwise _ _ hpairs
  -- the rows are exactly the small primes
  have hmem : ∀ p, (∃ r ∈ c.rows, r.p = p) ↔ IsPrime p ∧ p ≤ c.s := by
    intro p
    have h1 : p ∈ c.rows.map Row.p ↔ p ∈ P.filter (fun p => Nat.ble p c.s) := by rw [hrows]
    rw [List.mem_map, List.mem_filter, hP.2, Nat.ble_eq] at h1
    rw [h1]
    constructor
    · rintro ⟨⟨h2, _⟩, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
  have hprow : ∀ r ∈ c.rows, IsPrime r.p ∧ r.p ≤ c.s := fun r hr => (hmem r.p).1 ⟨r, hr, rfl⟩
  have hrow2 : ∀ r ∈ c.rows, 2 ≤ r.p ∧ r.p ≤ c.s := fun r hr =>
    ⟨(hprow r hr).1.1, (hprow r hr).2⟩
  have hpne : c.rows.Pairwise (fun r t => r.p ≠ t.p) := by
    have h1 : (c.rows.map Row.p).Pairwise (· ≠ ·) := by
      rw [hrows]; exact List.Pairwise.filter _ hP.1
    exact List.pairwise_map.1 h1
  -- a number `2 ≤ t ≤ n` without small prime factor is a large prime
  have hlarge : ∀ t, 2 ≤ t → t ≤ n → (∀ r ∈ c.rows, ¬ r.p ∣ t) → IsPrime t ∧ c.s < t := by
    intro t ht htn hno
    have hbig : ∀ q, IsPrime q → q ∣ t → c.s < q := by
      intro q hq hqt
      apply Classical.byContradiction
      intro h
      obtain ⟨r, hr, hrq⟩ := (hmem q).2 ⟨hq, by omega⟩
      exact hno r hr (hrq ▸ hqt)
    obtain ⟨q, hq, u, rfl⟩ := exists_prime_dvd t ht
    have hqs := hbig q hq (Nat.dvd_mul_right q u)
    by_cases hu : u = 1
    · subst hu; rw [Nat.mul_one]; exact ⟨hq, hqs⟩
    · exfalso
      have hu0 : u ≠ 0 := by rintro rfl; simp at ht
      obtain ⟨q', hq', hqu⟩ := exists_prime_dvd u (by omega)
      have h1 := hbig q' hq' (Nat.dvd_trans hqu (Nat.dvd_mul_left u q))
      have h2 := Nat.le_of_dvd (by omega) hqu
      have h3 : (c.s + 1) * (c.s + 1) ≤ q * u := Nat.mul_le_mul hqs (by omega)
      omega
  -- slack of multiples of two small primes
  have hslack : ∀ x, 1 ≤ x → x ≤ n → ∀ r ∈ c.rows, ∀ t ∈ c.rows, r.p ≠ t.p → r.p ∣ x → t.p ∣ x →
      x + (c.D + 1) ≤ cover c.rows Row.p Row.w x := by
    intro x hx1 hxn r hr t ht hne hrx htx
    have hcop := (hprow r hr).1.coprime' (hprow t ht).1 hne
    have hd : r.p * t.p ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hrx htx
    have hrt : r ≠ t := fun h => hne (h ▸ rfl)
    have h1 := two_le_cover c.rows Row.p Row.w x r t hr ht hrt hrx htx
    have h2 : r.p * t.p * (c.B / (r.p * t.p)) + c.D < r.w + t.w := by
      rcases pairwise_or hpairs r hr t ht hrt with h | h
      · simp only [pairOK, Bool.and_eq_true, Nat.blt_eq] at h
        exact h.2
      · simp only [pairOK, Bool.and_eq_true, Nat.blt_eq] at h
        have := h.2
        rw [Nat.mul_comm t.p r.p] at this
        omega
    have h3 : x ≤ r.p * t.p * (c.B / (r.p * t.p)) := by
      obtain ⟨y, rfl⟩ := hd
      have h0 : 0 < r.p * t.p := by
        have h5 := (hrow2 r hr).1
        have h6 := (hrow2 t ht).1
        exact Nat.mul_pos (by omega) (by omega)
      apply Nat.mul_le_mul_left
      rw [Nat.le_div_iff_mul_le h0, Nat.mul_comm]
      omega
    omega
  -- dual feasibility
  have hfeas : ∀ x, 1 ≤ x → x ≤ n → x ≤ (if x = 1 then 1 else 0) +
      (cover c.rows Row.p Row.w x + cover (large c.s n) id (fun q => q + bonus c.bs q) x) := by
    intro x hx1 hxn
    by_cases hx : x = 1
    · subst hx; simp only [ite_true]; omega
    · by_cases h1 : ∃ r ∈ c.rows, r.p ∣ x
      · obtain ⟨r, hr, hrx⟩ := h1
        by_cases h2 : ∃ t ∈ c.rows, r.p ≠ t.p ∧ t.p ∣ x
        · obtain ⟨t, ht, hne, htx⟩ := h2
          have := hslack x hx1 hxn r hr t ht hne hrx htx
          omega
        · have hw := le_cover c.rows Row.p Row.w x r hr hrx
          obtain ⟨k, t, hxt, hpt⟩ := split_pow r.p (hrow2 r hr).1 x hx1
          have hpos : 0 < r.p ^ k := Nat.pow_pos (by have := (hrow2 r hr).1; omega)
          cases k with
          | zero =>
            exfalso
            rw [Nat.pow_zero, Nat.one_mul] at hxt
            exact hpt (hxt ▸ hrx)
          | succ k =>
            have ht0 : t ≠ 0 := by rintro rfl; simp at hxt; omega
            have hpk : r.p * r.p ^ k = r.p ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hle : r.p ^ (k + 1) ≤ x := by
              rw [hxt]; exact Nat.le_mul_of_pos_right _ (by omega)
            have hsp := dualOK_spec c.B c.s c.rows c.bs r.p r.w hrow2 40 r.p (hdual r hr) k
              (by rw [hpk]; omega)
            rw [hpk] at hsp
            by_cases ht1 : t = 1
            · rw [ht1, Nat.mul_one] at hxt
              have := hsp.1
              omega
            · have htx : t ∣ x := ⟨r.p ^ (k + 1), by rw [Nat.mul_comm]; exact hxt⟩
              have htn : t ≤ n := Nat.le_trans (Nat.le_of_dvd (by omega) htx) hxn
              have hl := hlarge t (by omega) htn (by
                intro r' hr' hd
                by_cases h3 : r.p = r'.p
                · exact hpt (h3 ▸ hd)
                · exact h2 ⟨r', hr', h3, Nat.dvd_trans hd htx⟩)
              have h4 := hsp.2 t hl.1 hl.2 (by omega)
              have h5 := le_cover (large c.s n) id (fun q => q + bonus c.bs q) x t
                (mem_large.2 ⟨htn, hl⟩) htx
              omega
      · have hl := hlarge x (by omega) hxn (fun r hr hd => h1 ⟨r, hr, hd⟩)
        have h5 := le_cover (large c.s n) id (fun q => q + bonus c.bs q) x x
          (mem_large.2 ⟨hxn, hl⟩) (Nat.dvd_refl x)
        omega
  -- shape of the primal entries
  have hm : ∀ r ∈ c.rows, ∃ k, r.m c.A = r.p ^ (k + 1) * (if r.q = 0 then 1 else r.q) ∧
      r.m c.A ≤ c.A ∧ (r.q ≠ 0 → IsPrime r.q ∧ c.s < r.q) := by
    intro r hr
    have h1 := hrowOK r hr
    simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq,
      Nat.blt_eq, List.all_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    have h1 : r.e c.A ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
    by_cases hq : r.q = 0
    · have he : r.e c.A = maxPow r.p c.A 40 1 := by simp [Row.e, hq]
      have hme : r.m c.A = r.e c.A := by simp [Row.m, hq]
      obtain ⟨⟨k, hk⟩, hle⟩ := maxPow_spec r.p c.A 40 1
      rw [he] at h1
      cases k with
      | zero => exact absurd (by simpa using hk) h1
      | succ k =>
        refine ⟨k, ?_, ?_, fun h => absurd hq h⟩
        · rw [hme, he, hk]; simp [hq]
        · rw [hme, he]; exact hle hA1
    · have hqb : Nat.beq r.q 0 = false := by
        cases h : Nat.beq r.q 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hq
      have he : r.e c.A = maxPow r.p (c.A / r.q) 40 1 := by simp [Row.e, hqb]
      have hme : r.m c.A = r.e c.A * r.q := by simp [Row.m, hqb]
      rcases h2 with h2 | ⟨⟨h2, h3⟩, h4⟩
      · exact absurd (Nat.eq_of_beq_eq_true h2) hq
      · have hpq := hlarge r.q (by have := (hrow2 r hr); omega) (by omega) (by
          intro t ht hd
          have h5 := h4 t ht
          rw [Nat.mod_eq_zero_of_dvd hd] at h5
          exact absurd h5 (by decide))
        obtain ⟨⟨k, hk⟩, hle⟩ := maxPow_spec r.p (c.A / r.q) 40 1
        have hqpos : 0 < r.q := by omega
        have h1A : 1 ≤ c.A / r.q := by
          rw [Nat.le_div_iff_mul_le hqpos]; omega
        rw [he] at h1
        cases k with
        | zero => exact absurd (by simpa using hk) h1
        | succ k =>
          refine ⟨k, ?_, ?_, fun _ => hpq⟩
          · rw [hme, he, hk]; simp [hq]
          · rw [hme, he]
            exact (Nat.le_div_iff_mul_le hqpos).1 (hle h1A)
  have hm2 : ∀ r ∈ c.rows, 2 ≤ r.m c.A ∧ r.m c.A ≤ n := by
    intro r hr
    obtain ⟨k, h1, h2, _⟩ := hm r hr
    refine ⟨?_, by omega⟩
    have h3 := (hrow2 r hr).1
    have h4 : 1 ≤ r.p ^ k := Nat.pow_pos (by omega)
    have h5 : 2 * 1 ≤ r.p * r.p ^ k := Nat.mul_le_mul h3 h4
    have h6 : 1 ≤ (if r.q = 0 then 1 else r.q) := by split <;> omega
    have h7 := Nat.mul_le_mul h5 h6
    rw [h1, Nat.pow_succ, Nat.mul_comm (r.p ^ k)]
    omega
  -- a number coprime to `p` and to `q` is coprime to the entry
  have hmc : ∀ r ∈ c.rows, ∀ y, Nat.Coprime r.p y → (r.q ≠ 0 → Nat.Coprime r.q y) →
      Nat.Coprime (r.m c.A) y := by
    intro r hr y h1 h2
    obtain ⟨k, h3, _, _⟩ := hm r hr
    rw [h3]
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left _ h1
    · split
      · exact Nat.coprime_one_left y
      · next h => exact h2 h
  -- the primal set
  let rest := (large c.s n).filter (fun q => !(c.rows.map Row.q).contains q)
  have hrest : ∀ q ∈ rest, q ≤ n ∧ IsPrime q ∧ c.s < q ∧ ∀ r ∈ c.rows, r.q ≠ q := by
    intro q hq
    have h1 := List.mem_filter.1 hq
    obtain ⟨h2, h3, h4⟩ := mem_large.1 h1.1
    refine ⟨h2, h3, h4, fun r hr h => ?_⟩
    have h5 := h1.2
    have h6 : q ∈ c.rows.map Row.q := List.mem_map.2 ⟨r, hr, h⟩
    simp [h6] at h5
  have hT : Admissible n (1 :: (c.rows.map (Row.m c.A) ++ rest)) := by
    have hne : ∀ x y, 2 ≤ x → Nat.Coprime x y → x ≠ y ∧ Nat.Coprime x y := by
      intro x y hx h
      refine ⟨?_, h⟩
      rintro rfl
      rw [Nat.Coprime, Nat.gcd_self] at h
      omega
    constructor
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          have := hm2 r hr
          omega
        · obtain ⟨h1, h2, _⟩ := hrest x hx
          have := h2.1
          omega
    · rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy
        refine ⟨?_, Nat.coprime_one_left y⟩
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
          have := hm2 r hr
          omega
        · have := (hrest y hy).2.1.1
          omega
      · rw [List.pairwise_map]
        have hboth := hpairs.and hpne
        refine List.Pairwise.imp_of_mem ?_ hboth
        intro r t hr ht hrt
        obtain ⟨h1, h2⟩ := hrt
        simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
        obtain ⟨_, _, _, hrq⟩ := hm r hr
        obtain ⟨_, _, _, htq⟩ := hm t ht
        have hpr := hprow r hr
        have hpt := hprow t ht
        apply hne _ _ (hm2 r hr).1
        apply hmc r hr
        · apply Nat.Coprime.symm
          apply hmc t ht
          · exact hpt.1.coprime' hpr.1 (Ne.symm h2)
          · intro h
            have := htq h
            exact this.1.coprime' hpr.1 (by omega)
        · intro h
          have h3 := hrq h
          apply Nat.Coprime.symm
          apply hmc t ht
          · exact hpt.1.coprime' h3.1 (by omega)
          · intro h'
            refine (htq h').1.coprime' h3.1 ?_
            intro h4
            rcases h1.1 with h5 | h5
            · exact h (Nat.eq_of_beq_eq_true h5)
            · rw [h4] at h5
              simp at h5
      · refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ (large_ne c.s n))
        intro x y hx hy hxy
        exact ⟨hxy, (hrest x hx).2.1.coprime' (hrest y hy).2.1 hxy⟩
      · intro x hx y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        obtain ⟨_, h1, h2, h3⟩ := hrest y hy
        obtain ⟨_, _, _, hrq⟩ := hm r hr
        have hpr := hprow r hr
        apply hne _ _ (hm2 r hr).1
        apply hmc r hr
        · exact hpr.1.coprime' h1 (by omega)
        · intro h
          exact (hrq h).1.coprime' h1 (h3 r hr)
  -- conclusion
  intro S hS a ha p r hp hr hpr hpa hra hsq
  have hle : ∀ q, q ^ 2 ≤ n → q ≤ c.s := by
    intro q hq
    apply Classical.byContradiction
    intro h
    have : (c.s + 1) * (c.s + 1) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_two] at hq
    omega
  obtain ⟨r1, hr1, h1⟩ := (hmem p).2 ⟨hp, hle p hsq.1⟩
  obtain ⟨r2, hr2, h2⟩ := (hmem r).2 ⟨hr, hle r hsq.2⟩
  have hrange := hS.1.1
  have hbad := hslack a (hrange a ha).1 (hrange a ha).2 r1 hr1 r2 hr2 (by omega) (h1 ▸ hpa)
    (h2 ▸ hra)
  have hup := sum_map_le_slack (fun x => x) (fun x => (if x = 1 then 1 else 0) +
      (cover c.rows Row.p Row.w x + cover (large c.s n) id (fun q => q + bonus c.bs q) x))
    (c.D + 1) S a (fun x hx => hfeas x (hrange x hx).1 (hrange x hx).2) ha (by
      omega)
  rw [sum_map_add, sum_map_add] at hup
  have hu1 := sum_ite_le (fun x => x = 1) 1 S (hS.1.2.imp (by
    rintro x y ⟨hne, _⟩ ⟨rfl, rfl⟩
    exact hne rfl))
  have hu2 := sum_cover_le Row.p Row.w S hS.1.2 c.rows (fun r hr => (hrow2 r hr).1)
  have hu3 := sum_cover_le id (fun q => q + bonus c.bs q) S hS.1.2 (large c.s n)
    (fun q hq => (mem_large.1 hq).2.1.1)
  rw [sum_map_add] at hu3
  have hu4 := sum_bonus_le (large c.s n) (large_ne c.s n) c.bs
  have hu5 := sum_le_filter (large c.s n) (large_ne c.s n) (c.rows.map Row.q)
  have hopt := hS.2 _ hT
  rw [List.sum_cons, List.sum_append] at hopt
  have hid : ∀ l : List Nat, (l.map (fun x => x)).sum = l.sum := fun l => by simp
  rw [hid] at hup hu3
  change _ ≤ rest.sum + _ at hu5
  omega

theorem strong_of_chain {P : List Nat} {M : Nat} (hP : PrimeList P M) :
    ∀ (cs : List Cert) (a b : Nat), checkChain P M a b cs = true →
      ∀ n, a ≤ n → n ≤ b → Strong n
  | [], a, b, h => by
    intro n h1 h2
    simp only [checkChain, Nat.blt_eq] at h
    omega
  | c :: cs, a, b, h => by
    intro n h1 h2
    simp only [checkChain, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases h3 : n ≤ c.B
    · exact strong_of_check hP c h.1.2 (by omega) h3
    · exact strong_of_chain hP cs (c.B + 1) b h.2 n (by omega) h2

/-! ## The list of primes -/

theorem isPrimeB_iff {p : Nat} (h : p < 1024) : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.blt_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, ?_⟩
    have key : ∀ d, 2 ≤ d → d * d ≤ p → ¬ d ∣ p := by
      intro d hd hdp hdv
      have hd32 : d < 32 := by
        apply Classical.byContradiction
        intro hc
        have : 32 * 32 ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        omega
      rcases hall d hd32 with (h3 | h3) | h3
      · omega
      · omega
      · rw [Nat.mod_eq_zero_of_dvd hdv] at h3
        exact absurd h3 (by decide)
    rintro d ⟨e, he⟩
    apply Classical.byContradiction
    intro hc
    have hd0 : d ≠ 0 := by rintro rfl; simp at he; omega
    have he0 : e ≠ 0 := by rintro rfl; simp at he; omega
    have hd1 : d ≠ 1 := fun h => hc (Or.inl h)
    have he1 : e ≠ 1 := by rintro rfl; exact hc (Or.inr (by omega))
    by_cases hde : d ≤ e
    · have := Nat.mul_le_mul_left d hde
      exact key d (by omega) (by omega) ⟨e, he⟩
    · have := Nat.mul_le_mul_right e (show e ≤ d by omega)
      exact key e (by omega) (by omega) ⟨d, by rw [Nat.mul_comm]; exact he⟩
  · intro hp
    refine ⟨hp.1, fun d _ => ?_⟩
    by_cases h1 : d ≤ 1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p < d * d
      · exact Or.inl (Or.inr h2)
      · right
        cases h3 : Nat.beq (p % d) 0
        · rfl
        · exfalso
          have h4 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)
          rcases hp.2 d h4 with h5 | h5
          · omega
          · subst h5
            have : 2 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
            omega

theorem primeList_1000 : PrimeList primes1000 1000 := by
  constructor
  · exact List.Pairwise.filter _ List.nodup_range
  · intro p
    unfold primes1000
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(isPrimeB_iff (by omega)).1 h2, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, (isPrimeB_iff (by omega)).2 h1⟩

end Erdos879Small
