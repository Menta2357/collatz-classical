import MinY1175Signed
namespace MinYNeighborTransition
open MinYWeight1075
def Neighbor (C : Nat → Prop) (n : Nat) : Prop := C (n+1) → C n
theorem shift (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) : ∀ k n,C (iter k n) ↔ C n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k h => intro n; exact (h (F n)).trans (I n)
theorem step0L (t : Nat) : iter 2 (4*t+1)=3*t+1 := by
  have S0 : F (4*t+1)=6*t+2 := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (6*t+2)=3*t+1 := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1]
theorem step0R (t : Nat) : iter 2 (4*t+0)=1*t+0 := by
  have S0 : F (4*t+0)=2*t+0 := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (2*t+0)=1*t+0 := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1]
theorem step1L (t : Nat) : iter 2 (4*t+2)=3*t+2 := by
  have S0 : F (4*t+2)=2*t+1 := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (2*t+1)=3*t+2 := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1]
theorem step1R (t : Nat) : iter 2 (4*t+1)=3*t+1 := by
  have S0 : F (4*t+1)=6*t+2 := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (6*t+2)=3*t+1 := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1]
theorem step2L (t : Nat) : iter 2 (4*t+3)=9*t+8 := by
  have S0 : F (4*t+3)=6*t+5 := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (6*t+5)=9*t+8 := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1]
theorem step2R (t : Nat) : iter 2 (4*t+2)=3*t+2 := by
  have S0 : F (4*t+2)=2*t+1 := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (2*t+1)=3*t+2 := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1]
theorem step3L (t : Nat) : iter 2 (4*t+4)=1*t+1 := by
  have S0 : F (4*t+4)=2*t+2 := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (2*t+2)=1*t+1 := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1]
theorem step3R (t : Nat) : iter 2 (4*t+3)=9*t+8 := by
  have S0 : F (4*t+3)=6*t+5 := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (6*t+5)=9*t+8 := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1]

theorem descend (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) (T : 0<t) :
    (Neighbor C (4*t+1) ↔ Neighbor C (3*t+1)) ∧ 3*t+1<4*t+1 := by
  refine ⟨?_,by omega⟩
  unfold Neighbor
  rw [show 4*t+1+1=4*t+2 by omega,←shift C I 2 (4*t+2),step1L,
       ←shift C I 2 (4*t+1),step1R,show 3*t+1+1=3*t+2 by omega]
theorem direct (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) (O : t%2=1) :
    Neighbor C (4*t) := by
  unfold Neighbor
  have E : F (3*t+1)=F t := by unfold F; rw [if_pos (by omega),if_neg (by omega)]
  have R := step0R t
  simp only [Nat.one_mul,Nat.add_zero] at R
  rw [←shift C I 2 (4*t+1),step0L,←shift C I 2 (4*t),R]
  intro h
  have H := (I (3*t+1)).mpr h
  rw [E] at H
  exact (I t).mp H
end MinYNeighborTransition
