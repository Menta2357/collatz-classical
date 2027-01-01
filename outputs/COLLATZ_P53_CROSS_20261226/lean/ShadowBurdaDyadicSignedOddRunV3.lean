import ShadowBurdaDyadicMod16ThreeNetFamilies
namespace ShadowBurdaDyadicSignedOddRunV3
open TerrasClock
set_option maxHeartbeats 600000
def minusStep (a : Nat) : Nat := if a%2=0 then a/2 else (3*a-1)/2
def minusOrbit (a : Nat) : Nat → Nat
 | 0 => a
 | k+1 => minusOrbit (minusStep a) k
def evens (a : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => (if a%2=0 then 1 else 0)+evens (minusStep a) k
theorem evens_le (a k : Nat) : evens a k≤k := by
  induction k generalizing a with
  | zero => simp [evens]
  | succ k ih =>
    rw [evens]
    have H := ih (minusStep a)
    split <;> omega
theorem lower (a k : Nat) : a ≤ 2^(evens a k)*minusOrbit a k := by
  induction k generalizing a with
  | zero => simp [evens,minusOrbit]
  | succ k ih =>
    have H := ih (minusStep a)
    by_cases E : a%2=0
    · have X : a=2*minusStep a := by simp [minusStep,E]; omega
      simp only [evens,E,if_pos,minusOrbit,Nat.pow_add]
      have D := Nat.mul_le_mul_left 2 H
      rw [←X] at D
      simpa only [Nat.mul_assoc] using D
    · have X : a≤minusStep a := by simp [minusStep,E]; omega
      simp only [evens,E,if_false,Nat.zero_add,minusOrbit]
      exact Nat.le_trans X H
theorem noAlignedUnit (n k : Nat) (E : evens (3^n+1) k=n) :
    minusOrbit (3^n+1) k≠1 := by
  intro H
  have B := lower (3^n+1) k
  rw [E,H,Nat.mul_one] at B
  have M : (2:Nat)^n≤3^n := Nat.pow_le_pow_left (by decide) n
  omega
theorem signedBook (a x k s : Nat) (E : x+a=2^k*s) :
    orbit x k+minusOrbit a k=3^(k-evens a k)*s := by
  induction k generalizing a x s with
  | zero => simpa [orbit,minusOrbit,evens] using E
  | succ k ih =>
    have eq : x+a=2*(2^k*s) := by rw [E,Nat.pow_succ]; ac_rfl
    have H : orbit x (k+1)=orbit (shortcut x) k := by rw [show k+1=1+k by omega,orbit_add]; rfl
    have ev := evens_le (minusStep a) k
    by_cases A : a%2=0
    · have X : x%2≠1 := by omega
      have P : shortcut x+minusStep a=2^k*s := by unfold shortcut minusStep; rw [if_neg X,if_pos A]; omega
      have Q := ih (minusStep a) (shortcut x) s P
      rw [H,minusOrbit,evens,if_pos A]
      rw [show k+1-(1+evens (minusStep a) k)=k-evens (minusStep a) k by omega]
      exact Q
    · have X : x%2=1 := by omega
      have P : shortcut x+minusStep a=2^k*(3*s) := by
        unfold shortcut minusStep; rw [if_pos X,if_neg A]
        rw [show 2^k*(3*s)=3*(2^k*s) by ac_rfl]
        omega
      have Q := ih (minusStep a) (shortcut x) (3*s) P
      rw [H,minusOrbit,evens,if_neg A,Nat.zero_add]
      rw [show k+1-evens (minusStep a) k=(k-evens (minusStep a) k)+1 by omega,Nat.pow_succ,Nat.mul_assoc]
      exact Q
theorem allOddOne (k : Nat) : minusOrbit 1 k=1 ∧ evens 1 k=0 := by
  induction k with
  | zero => decide
  | succ k ih => simpa [minusOrbit,evens,minusStep] using ih
theorem noAlignedMeet (n k d : Nat) (dk : 0<d) (np : 0<n) (kn : n≤k)
    (E : evens (3^n+1) k=n) :
    orbit (2^k*d-1) k ≠ orbit (3^n*(2^k*d-1)-1) k := by
  let c:=2^k*d-1
  by_cases cp : 0<c
  · have C : c+1=2^k*d := by
      unfold c
      have P : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) dk
      omega
    let x:=3^n*c-1
    have Xp : 0<3^n*c := Nat.mul_pos (Nat.pow_pos (by decide)) cp
    have X : x+(3^n+1)=2^k*(3^n*d) := by
      unfold x
      calc
        _=3^n*(c+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
        _=_ := by rw [C]; ac_rfl
    have L := signedBook 1 c k d C
    have Q := allOddOne k
    rw [Q.1,Q.2,Nat.sub_zero] at L
    have R := signedBook (3^n+1) x k (3^n*d) X
    rw [E,←Nat.mul_assoc,←Nat.pow_add,show k-n+n=k by omega] at R
    intro W
    change orbit c k=orbit x k at W
    rw [←W,←L] at R
    have Z : minusOrbit (3^n+1) k=1 := by omega
    exact noAlignedUnit n k E Z
  · have C : c=0 := by omega
    have P : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) dk
    have W : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 1≤k)
    have V := Nat.mul_le_mul_right d W
    unfold c at C
    omega
end ShadowBurdaDyadicSignedOddRunV3
