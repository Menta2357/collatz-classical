import ShadowBurdaDyadicSignedBridge19AdaptiveDistinct
namespace ShadowBurdaDyadicSignedCycle41
open TerrasClock ShadowBurdaDyadicSignedOddRunV3 ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaDyadicSignedCut19
set_option maxHeartbeats 600000
theorem minusAdd (a k l : Nat) : minusOrbit a (k+l)=minusOrbit (minusOrbit a k) l := by
  induction k generalizing a with
  | zero => simp [minusOrbit]
  | succ k ih =>
    rw [show k+1+l=k+l+1 by omega,minusOrbit,minusOrbit]
    exact ih _
theorem evensAdd (a k l : Nat) : evens a (k+l)=evens a k+evens (minusOrbit a k) l := by
  induction k generalizing a with
  | zero => simp [evens,minusOrbit]
  | succ k ih =>
    rw [show k+1+l=k+l+1 by omega,evens,evens,minusOrbit,ih,Nat.add_assoc]
theorem cycle (h : Nat) : minusOrbit 41 (11*h)=41 ∧ evens 41 (11*h)=4*h := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    rw [show 11*(h+1)=11*h+11 by omega,minusAdd,evensAdd,ih.1,ih.2]
    have A : minusOrbit 41 11=41 := by decide +kernel
    have B : evens 41 11=4 := by decide +kernel
    rw [A,B]
    omega
theorem anchor (n h : Nat) (N : n=4 ∨ n=5) :
    minusOrbit (3^n+1) (12+11*h)=41 ∧ evens (3^n+1) (12+11*h)=n+1+4*h := by
  have C : minusOrbit (3^n+1) 12=41 ∧ evens (3^n+1) 12=n+1 := by rcases N with rfl|rfl <;> decide +kernel
  rw [minusAdd,evensAdd,C.1,C.2,(cycle h).1,(cycle h).2]
  exact ⟨rfl,rfl⟩
theorem cut (n h d : Nat) (N : n=4 ∨ n=5) (D : 0<d) :
    orbit (c (12+11*h) d) (12+11*h)+1=3^(12+11*h)*d ∧
    orbit (x n (12+11*h) d) (12+11*h)+41=3^(11+7*h)*d := by
  let m:=12+11*h
  have V : 0<2^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) D
  have L : c m d+1=2^m*d := by unfold c; omega
  have C : 0<c m d := by
    have Z := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤m by unfold m; omega)
    have J := Nat.mul_le_mul_right d Z
    unfold c
    change 2*d≤2^m*d at J
    omega
  have XP : 0<3^n*c m d := Nat.mul_pos (Nat.pow_pos (by decide)) C
  have E : x n m d+(3^n+1)=2^m*(3^n*d) := by
    unfold x
    calc
      _=3^n*(c m d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _=_ := by rw [L]; ac_rfl
  have R := signedBook (3^n+1) (x n m d) m (3^n*d) E
  obtain ⟨A,B⟩ := anchor n h N
  change minusOrbit (3^n+1) m=41 at A
  change evens (3^n+1) m=n+1+4*h at B
  rw [A,B,←Nat.mul_assoc,←Nat.pow_add] at R
  have Q : m-(n+1+4*h)+n=11+7*h := by unfold m; rcases N with rfl|rfl <;> omega
  rw [Q] at R
  exact ⟨oddBook _ _ _ L,R⟩
end ShadowBurdaDyadicSignedCycle41
