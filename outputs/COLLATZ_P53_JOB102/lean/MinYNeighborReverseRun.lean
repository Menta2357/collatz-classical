import MinYNeighborSecondHeight
namespace MinYNeighborReverseRun
open MinYWeight1075 MinYNeighborTransition MinYNeighborHeight
def Reverse (C : Nat → Prop) (m : Nat) : Prop := C (3*m+2) → C m

theorem neighborStep (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) :
    Neighbor C (4*k+2) ↔ Reverse C (3*k+2) := by
  unfold Neighbor Reverse
  rw [show 4*k+2+1=4*k+3 by omega,←shift C I 2 (4*k+3),step2L,
      ←shift C I 2 (4*k+2),step2R,show 3*(3*k+2)+2=9*k+8 by omega]

theorem oddStep (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (u : Nat) (U : 0<u) :
    Reverse C (2*u-1) ↔ Reverse C (3*u-1) := by
  have E : F (2*u-1)=3*u-1 := by unfold F; rw [if_neg (by omega)]; omega
  have S : F (3*(2*u-1)+2)=3*(3*u-1)+2 := by unfold F; rw [if_neg (by omega)]; omega
  unfold Reverse
  rw [←I (2*u-1),E,←I (3*(2*u-1)+2),S]

theorem reverseHeight (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h u : Nat) (U : 0<u) :
    Reverse C (2^h*u-1) ↔ Reverse C (3^h*u-1) := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have K := oddStep C I (2^h*u) (Nat.mul_pos (Nat.pow_pos (by decide)) U)
    have H := ih (3*u) (by omega)
    rw [show 3*(2^h*u)=2^h*(3*u) by ac_rfl] at K
    rw [show 3^(h+1)*u=3^h*(3*u) by rw [Nat.pow_succ,Nat.mul_assoc]]
    exact K.trans H

theorem terminal (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (z : Nat) (Z : z%2=1) :
    Reverse C (2*z) := by
  have A : F (3*(2*z)+2)=3*z+1 := by unfold F; rw [if_pos (by omega)]; omega
  have B : F (2*z)=z := by unfold F; rw [if_pos (by omega)]; omega
  have E : F (3*z+1)=F z := by unfold F; rw [if_pos (by omega),if_neg (by omega)]
  unfold Reverse
  rw [←I (3*(2*z)+2),A,←I (2*z),B,←I (3*z+1),E,I z]
  exact id

theorem closeHeight (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h u : Nat)
    (U : 0<u) (H : (3^h*u)%4=3) : Reverse C (2^h*u-1) := by
  apply (reverseHeight C I h u U).mpr
  let z := (3^h*u-1)/2
  have E : 3^h*u-1=2*z := by dsimp [z]; omega
  have Z : z%2=1 := by dsimp [z]; omega
  rw [E]
  exact terminal C I z Z

theorem neighborReverseHeight (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n)
    (h v k r u : Nat) (V : 0<v) (U : 0<u)
    (E : 1+3^h*v=4*k+2) (M : 3*k+3=2^r*u)
    (T : (3^r*u)%4=3) : Neighbor C (1+4^h*v) := by
  apply (run C I h v V).mpr
  rw [E]
  apply (neighborStep C I k).mpr
  rw [show 3*k+2=2^r*u-1 by omega]
  exact closeHeight C I r u U T
end MinYNeighborReverseRun
