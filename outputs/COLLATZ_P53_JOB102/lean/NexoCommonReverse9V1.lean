import Std
namespace CommonReverse9
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def F (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2
def iter : Nat → Nat → Nat
 | 0,x => x
 | h+1,x => iter h (F x)
theorem iterateC (C : Nat → Prop) (I : ∀ x,C (F x)↔C x) (h x : Nat) :
    C (iter h x)↔C x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => exact (ih (F x)).trans (I x)
theorem oddStep (s : Nat) (hs : 0<s) : F (2*s-1)=3*s-1 := by
  unfold F;rw [if_neg (by omega : (2*s-1)%2≠0)];omega
theorem oddRun (h s : Nat) (hs : 0<s) :
    iter h (2^h*s-1)=3^h*s-1 := by
  induction h generalizing s with
  | zero => simp [iter]
  | succ h ih =>
    rw [Nat.pow_succ, iter,show 2^h*2*s=2*(2^h*s) by ac_rfl,oddStep (2^h*s) (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) hs)]
    rw [show 3*(2^h*s)=2^h*(3*s) by ac_rfl,ih (3*s) (by omega),Nat.pow_succ,Nat.mul_assoc]
theorem first (h s : Nat) (hs : 0<s) :
    iter h (9*(2^h*s-1)+8)=9*(3^h*s-1)+8 := by
  have P : 0<2^h*s := Nat.mul_pos (Nat.pow_pos (by decide)) hs
  have Q : 0<3^h*s := Nat.mul_pos (Nat.pow_pos (by decide)) hs
  rw [show 9*(2^h*s-1)+8=2^h*(9*s)-1 by rw [←Nat.mul_left_comm];omega,
      oddRun h (9*s) (by omega)]
  rw [←Nat.mul_left_comm];omega
theorem evenStep (u : Nat) : F (2*u)=u := by unfold F;rw [if_pos (by omega)];omega
theorem finalTwo (u : Nat) (odd : u%2=1) :
    iter 2 (2*u)=(3*u+1)/2 ∧
    iter 2 (9*(2*u)+8)=9*((3*u+1)/2)+2 := by
  constructor
  · change F (F (2*u))=_
    rw [evenStep]
    unfold F
    rw [if_neg (by omega : u%2≠0)]
  · change F (F (9*(2*u)+8))=_
    rw [show 9*(2*u)+8=2*(9*u+4) by omega,evenStep]
    unfold F;rw [if_neg (by omega : (9*u+4)%2≠0)]
    omega
theorem finalFour (u : Nat) :
    iter 2 (4*u)=u ∧ iter 2 (9*(4*u)+8)=9*u+2 := by
  constructor
  · change F (F (4*u))=u
    rw [show 4*u=2*(2*u) by omega,evenStep,evenStep]
  · change F (F (9*(4*u)+8))=_
    rw [show 9*(4*u)+8=2*(2*(9*u+2)) by omega,evenStep,evenStep]
theorem bridge (C : Nat → Prop) (I : ∀ x,C (F x)↔C x)
    (h s u q : Nat) (hs : 0<s)
    (B : (3^h*s-1=2*u ∧ u%2=1 ∧ q=(3*u+1)/2) ∨ (3^h*s-1=4*u ∧ q=u)) :
    (C (9*(2^h*s-1)+8) → C (2^h*s-1)) ↔ (C (9*q+2) → C q) := by
  have L := iterateC C I h (2^h*s-1)
  have R := iterateC C I h (9*(2^h*s-1)+8)
  rw [oddRun h s hs] at L
  rw [first h s hs] at R
  rw [←L,←R]
  rcases B with ⟨E,o,Q⟩|⟨E,Q⟩
  · subst q
    rw [E]
    have L2 := iterateC C I 2 (2*u)
    have R2 := iterateC C I 2 (9*(2*u)+8)
    rw [(finalTwo u o).1] at L2
    rw [(finalTwo u o).2] at R2
    rw [←L2,←R2]
  · subst q
    rw [E]
    have L2 := iterateC C I 2 (4*u)
    have R2 := iterateC C I 2 (9*(4*u)+8)
    rw [(finalFour u).1] at L2
    rw [(finalFour u).2] at R2
    rw [←L2,←R2]
#print axioms bridge
end CommonReverse9
