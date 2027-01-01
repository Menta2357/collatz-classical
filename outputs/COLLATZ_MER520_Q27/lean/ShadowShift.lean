import NexoInversePositiveShadow
import WindowObstruction

namespace MCMinimum
open TerrasClock (orbit shortcut oddCount orbit_add oddCount_add)
open NexoInversePositiveShadow
set_option maxHeartbeats 1200000

theorem positive {v : Nat} (h : 0<v) (n : Nat) : 0<orbit v n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [orbit]
    unfold shortcut
    split <;> omega

theorem reverseReal {z : Nat} (pos : 0<z) (l : Nat) :
    Inv (orbit z l) z (oddCount z l) l := by
  induction l with
  | zero => exact Inv.nil z
  | succ l ih =>
    rw [oddCount]
    by_cases h : orbit z l%2=1
    · rw [if_pos h]
      exact Inv.odd (positive pos l) (TerrasClock.shortcut_odd h).symm ih
    rw [if_neg h,Nat.add_zero]
    apply Inv.even
    rw [orbit,TerrasClock.shortcut_even (by omega : orbit z l%2=0)]
    exact ih

theorem forwardReal {u z p r : Nat} (rev : Inv u z p r) : orbit z r=u := by
  induction rev with
  | nil => rfl
  | @even n z p l h ih =>
    rw [orbit,ih]
    unfold shortcut
    split <;> omega
  | @odd n k z p l pos eq h ih =>
    rw [orbit,ih]
    unfold shortcut
    split <;> omega

theorem cycleOne (n : Nat) : orbit 1 n=1 ∨ orbit 1 n=2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [orbit]
    rcases ih with h|h
    · rw [h]; exact Or.inr rfl
    · rw [h]; exact Or.inl rfl

/-- An entire ternary interval, not just its left endpoint, lifts the positive shadow. -/
theorem shadowCost {u z p r d : Nat} (rev : Inv u z p r) (lo : 3^d≤u)
    (hi : 9*u+9≤22*3^d) : 3^p≤3^d*2^r := by
  have pos := Nat.pow_pos (n:=d) (by decide : 0<3)
  have Z := NexoInversePositiveShadow.pos rev (by omega)
  have sl := slope rev
  apply Nat.le_of_not_gt
  intro bad
  have small : z<3 := by
    have maxu : u<3*3^d := by omega
    have H := Nat.mul_lt_mul_of_pos_left maxu (Nat.pow_pos (n:=r) (by decide : 0<2))
    rw [show 2^r*(3*3^d)=3^d*2^r*3 by ac_rfl] at H
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans (Nat.lt_of_le_of_lt sl H)
      (Nat.mul_lt_mul_of_pos_right bad (by decide : 0<3)))
  have two : u=1 ∨ u=2 := by
    rw [←forwardReal rev]
    rcases (show z=1 ∨ z=2 by omega) with hz|hz
    · rw [hz]; exact cycleOne r
    · rw [hz]; exact (show orbit (orbit 1 1) r=1 ∨ orbit (orbit 1 1) r=2 by
        rw [←orbit_add]; exact cycleOne (1+r))
  have zero : d=0 := by
    have := fun h : 1≤d => Nat.pow_le_pow_right (by decide : 0<3) h
    by_cases old : 1≤d
    · have h := this old; omega
    omega
  rw [zero,Nat.pow_zero] at hi bad
  rw [show u=1 by omega,Nat.mul_one] at sl
  have := Nat.le_trans (Nat.le_mul_of_pos_right _ Z) sl
  omega

theorem shifted {w z p r d L D x : Nat} (start : x=1+3^L*D)
    (rev : Inv w z p r) (lo : 3^d*x≤w) (hi : 9*(w+1)≤9*(3^d*x)+13*3^d) (hp : p≤d+L) :
    x≤z := by
  have eq : 3^d*x=3^d+3^(d+L)*D := by
    rw [start,Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_assoc]
  rw [eq] at hi
  rw [eq] at lo
  let u := w-3^(d+L)*D
  have pu : 3^d≤u := by unfold u; omega
  have gd := Nat.pow_pos (n:=d) (by decide : 0<3)
  obtain ⟨b,h,e⟩ := shadow rev u (d+L) D (by omega) (by unfold u; omega) hp
  have ratio := shadowCost h pu (by unfold u; omega)
  have mul := Nat.mul_le_mul_right D (Nat.mul_le_mul_left (3^(d+L-p)) ratio)
  have bound : 3^L*D≤3^(d+L-p)*2^r*D := by
    apply Nat.le_of_mul_le_mul_left _ gd
    calc
      _ = 3^(d+L-p)*3^p*D := by
        rw [←Nat.pow_add, Nat.sub_add_cancel hp,Nat.pow_add,Nat.mul_assoc]
      _ ≤ _ := mul
      _ = _ := by ac_rfl
  have pos := NexoInversePositiveShadow.pos h (by omega)
  omega

end MCMinimum
