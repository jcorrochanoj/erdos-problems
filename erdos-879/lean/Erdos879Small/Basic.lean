/-!
# Erdős #879, strong structure for a fixed `n`: statement and certificate checker

Pure Lean 4 (no Mathlib). Finite sets of naturals are lists with pairwise distinct members.
-/

namespace Erdos879Small

/-- Primality, spelled out (no Mathlib). -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- `S` lists the elements of a subset of `{1, …, n}`; distinct members are coprime. -/
def Admissible (n : Nat) (S : List Nat) : Prop :=
  (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧ S.Pairwise (fun x y => x ≠ y ∧ Nat.Coprime x y)

/-- Admissible with maximal sum. -/
def Optimal (n : Nat) (S : List Nat) : Prop :=
  Admissible n S ∧ ∀ T, Admissible n T → T.sum ≤ S.sum

/-- Strong structure at `n`: no element of ANY optimal set is divisible by two distinct primes
whose squares are at most `n`. -/
def Strong (n : Nat) : Prop :=
  ∀ S, Optimal n S → ∀ a ∈ S, ∀ p r, IsPrime p → IsPrime r → p ≠ r → p ∣ a → r ∣ a →
    ¬ (p ^ 2 ≤ n ∧ r ^ 2 ≤ n)

/-! ## Certificates -/

/-- One row per small prime `p`: matched large prime `q` (`0` = none) and dual weight `w`. -/
structure Row where
  p : Nat
  q : Nat
  w : Nat

/-- A certificate for all `n` with `A ≤ n ≤ B`. The dual weight of a large prime `x` is `x` plus
the bonuses listed for `x` in `bs`. `D` bounds the primal-dual gap. -/
structure Cert where
  A : Nat
  B : Nat
  s : Nat
  D : Nat
  rows : List Row
  bs : List (Nat × Nat)

/-- Multiply `e` by `p` while the result is `≤ n` (at most `fuel` times). -/
def maxPow (p n : Nat) : Nat → Nat → Nat
  | 0, e => e
  | f + 1, e => bif Nat.ble (e * p) n then maxPow p n f (e * p) else e

/-- The power of `p` used by the primal set. -/
def Row.e (A : Nat) (r : Row) : Nat :=
  bif Nat.beq r.q 0 then maxPow r.p A 40 1 else maxPow r.p (A / r.q) 40 1

/-- The element of the primal set that carries `p`. -/
def Row.m (A : Nat) (r : Row) : Nat :=
  bif Nat.beq r.q 0 then r.e A else r.e A * r.q

/-- `y` is divisible by a small prime, or has a bonus. -/
def skip (rows : List Row) (bs : List (Nat × Nat)) (y : Nat) : Bool :=
  rows.any (fun r => Nat.beq (y % r.p) 0) || bs.any (fun x => Nat.beq x.1 y)

/-- An upper bound for the large primes `≤ y` without bonus. -/
def prevFree (s : Nat) (rows : List Row) (bs : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, y => y
  | f + 1, y => bif Nat.ble y s then 0 else
      bif skip rows bs y then prevFree s rows bs f (y - 1) else y

/-- Dual feasibility for the multiples `e`, `e * q` with `e` running over `e₀, e₀ p, e₀ p², …`. -/
def dualOK (B s : Nat) (rows : List Row) (bs : List (Nat × Nat)) (p w : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, e => bif Nat.ble e B then
      Nat.ble e w && Nat.ble ((e - 1) * prevFree s rows bs 400 (B / e)) w
        && bs.all (fun x => Nat.ble (e * x.1) B |>.not |>.or (Nat.ble (e * x.1) (w + x.1 + x.2)))
        && dualOK B s rows bs p w f (e * p)
    else true

/-- The primal entry of a row is legitimate: `p ∣ e`, and `q` is `0` or a large prime `≤ A`. -/
def rowOK (A s : Nat) (rows : List Row) (r : Row) : Bool :=
  (Nat.beq (r.e A) 1).not &&
    (Nat.beq r.q 0 || (Nat.blt s r.q && Nat.ble r.q A &&
      rows.all (fun t => (Nat.beq (r.q % t.p) 0).not)))

/-- Different rows use different `q`, and multiples of `p p'` have slack more than `D`. -/
def pairOK (B D : Nat) (r t : Row) : Bool :=
  (Nat.beq r.q 0 || (Nat.beq r.q t.q).not) &&
    Nat.blt (r.p * t.p * (B / (r.p * t.p)) + D) (r.w + t.w)

def pairsOK (f : Row → Row → Bool) : List Row → Bool
  | [] => true
  | r :: rs => rs.all (f r) && pairsOK f rs

/-- The checker. `P` must be the list of all primes `≤ M`. -/
def Cert.check (P : List Nat) (M : Nat) (c : Cert) : Bool :=
  Nat.ble 1 c.A && Nat.ble (c.s * c.s) c.A && Nat.blt c.B ((c.s + 1) * (c.s + 1)) && Nat.ble c.s M
    && (c.rows.map Row.p == P.filter (fun p => Nat.ble p c.s))
    && c.rows.all (rowOK c.A c.s c.rows)
    && c.rows.all (fun r => dualOK c.B c.s c.rows c.bs r.p r.w 40 r.p)
    && Nat.ble ((c.rows.map Row.w).sum + (c.rows.map Row.q).sum + (c.bs.map Prod.snd).sum)
        ((c.rows.map (Row.m c.A)).sum + c.D)
    && pairsOK (pairOK c.B c.D) c.rows

/-- The certificates are valid and cover `[a, b]` without holes. -/
def checkChain (P : List Nat) (M : Nat) : Nat → Nat → List Cert → Bool
  | a, b, [] => Nat.blt b a
  | a, b, c :: cs => Nat.ble c.A a && c.check P M && checkChain P M (c.B + 1) b cs

/-- Trial division, correct for `p < 32²`. -/
def isPrimeB (p : Nat) : Bool :=
  Nat.ble 2 p && (List.range 32).all (fun d => Nat.ble d 1 || Nat.blt p (d * d) ||
    (Nat.beq (p % d) 0).not)

/-- The primes `≤ 1000`. -/
def primes1000 : List Nat := (List.range 1001).filter isPrimeB

end Erdos879Small
