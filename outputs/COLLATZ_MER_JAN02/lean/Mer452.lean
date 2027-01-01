import Mer450

namespace Mer452
open TerrasClock Mer449 Mer450

structure Entry where
  p : Nat
  c0 : Nat
  c1 : Nat

def row (i : Fin 9) : Entry :=
  match i.val with
  | 0 => ⟨11, 2187, 1⟩
  | 1 => ⟨55, 1592, 5⟩
  | 2 => ⟨120, 1304, 11⟩
  | 3 => ⟨268, 1008, 25⟩
  | 4 => ⟨440, 824, 42⟩
  | 5 => ⟨661, 674, 65⟩
  | 6 => ⟨937, 545, 96⟩
  | 7 => ⟨1307, 422, 142⟩
  | _ => ⟨1770, 310, 209⟩

def mass (i : Fin 9) (side : Bool) :=
  if side then 4096-(row i).p else (row i).p

def price (i : Fin 9) (side : Bool) :=
  if side then (row i).c1 else (row i).c0

set_option exponentiation.threshold 4096 in
theorem dictionary : ∀ i : Fin 9, ∀ side : Bool,
    mass i side + mass i (!side) = 4096 ∧ price i side ≤ 2187 ∧
    4096^256 ≤ mass i side ^ 256 * 2^price i side ∧
    mass i side ^ 256 * 2^(price i side-1) < 4096^256 := by decide

abbrev Labels := Nat → Fin 9 × Bool

def table (l : Labels) : Table := fun r d =>
  price (l r).1 (xor d (l r).2)

def pay (l : Labels) (d : Bool) (y : Nat) :=
  let t := l (2^48*y%6561)
  mass t.1 (xor d t.2)

theorem bounded (l : Labels) : Bounded (table l) := by
  intro r _ d
  exact Nat.le_trans (dictionary (l r).1 (xor d (l r).2)).2.1 (by decide)

theorem budget (l : Labels) (y : Nat) : pay l false y + pay l true y = 4096 := by
  let t := l (2^48*y%6561)
  change mass t.1 (xor false t.2) + mass t.1 (xor true t.2) = 4096
  rw [show xor false t.2=t.2 by cases t.2 <;> rfl,
      show xor true t.2=(!t.2) by cases t.2 <;> rfl]
  exact (dictionary _ _).1

theorem kraftPrice (l : Labels) (d : Bool) (y : Nat) :
    4096^256 ≤ pay l d y ^ 256 * 2^fee (table l) d y :=
  (dictionary (l (2^48*y%6561)).1 (xor d (l (2^48*y%6561)).2)).2.2.1

theorem minimal (l : Labels) (d : Bool) (y c : Nat)
    (ok : 4096^256 ≤ pay l d y ^ 256 * 2^c) : fee (table l) d y ≤ c := by
  apply Nat.le_of_not_gt
  intro lt
  have tight : pay l d y ^ 256 * 2^(fee (table l) d y-1) < 4096^256 :=
    (dictionary (l (2^48*y%6561)).1 (xor d (l (2^48*y%6561)).2)).2.2.2
  have h : c ≤ fee (table l) d y - 1 := Nat.le_sub_one_of_lt lt
  exact Nat.not_lt_of_ge (Nat.le_trans ok (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) h))) tight

theorem multiplicity (l : Labels) (m n y : Nat) (xs : List Nat) (nd : xs.Nodup)
    (hits : ∀ z ∈ xs, orbit z n = y)
    (cap : ∀ z ∈ xs, actual (table l) z n ≤ 256*m) :
    xs.length ≤ 2^m :=
  Mer445.multiplicity (by decide : 0<4096) (by decide : 0<256)
    (fun v => Nat.le_of_eq (budget l v)) (kraftPrice l false) (kraftPrice l true)
    n y xs nd hits cap

theorem lowCost (l : Labels) (n y : Nat) (xs : List Nat) (nd : xs.Nodup)
    (hits : ∀ z ∈ xs, orbit z n = y)
    (low : ∀ z ∈ xs, 25*actual (table l) z n ≤ 1536*n) :
    xs.length ≤ 2^((6*n+24)/25) := by
  apply multiplicity l _ n y xs nd hits
  intro z hz
  have := low z hz
  omega

end Mer452
