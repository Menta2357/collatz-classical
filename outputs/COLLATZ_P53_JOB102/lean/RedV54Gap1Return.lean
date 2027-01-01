import AdaptiveOddRun
namespace RedV54
open AdaptiveOddRun
theorem adjacentReturn (m : Nat) :
    orbit (4*m+2) 2=3*m+2 ∧ orbit (4*m+1) 2=3*m+1 := by
  constructor
  · change F (F (4*m+2))=3*m+2
    have H:F (4*m+2)=2*m+1 := by unfold F;rw [if_neg (by omega)];omega
    rw [H];unfold F;rw [if_pos (by omega)];omega
  · change F (F (4*m+1))=3*m+1
    have H:F (4*m+1)=6*m+2 := by unfold F;rw [if_pos (by omega)];omega
    rw [H];unfold F;rw [if_neg (by omega)];omega
theorem adjacentRun (n c : Nat) :
    orbit (4^n*c+2) (2*n)=3^n*c+2 ∧
    orbit (4^n*c+1) (2*n)=3^n*c+1 := by
  induction n generalizing c with
  | zero => simp [orbit]
  | succ n ih =>
    have E4:4^(n+1)*c=4*(4^n*c) := by rw [Nat.pow_succ];ac_rfl
    have E3:3^(n+1)*c=3^n*(3*c) := by rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨L,R⟩:=adjacentReturn (4^n*c)
    obtain ⟨IL,IR⟩:=ih (3*c)
    rw [E4,E3,show 2*(n+1)=2+2*n by omega]
    constructor
    · rw [add,L,show 3*(4^n*c)=4^n*(3*c) by ac_rfl,IL]
    · rw [add,R,show 3*(4^n*c)=4^n*(3*c) by ac_rfl,IR]
theorem adjacentMeet5 (m : Nat) :
    orbit (32*m+6) 5=orbit (32*m+5) 5 := by
  change F (F (F (F (F (32*m+6)))))=F (F (F (F (F (32*m+5)))))
  have H1:F (32*m+6)=16*m+3 := by unfold F;rw [if_neg (by omega)];omega
  have H2:F (16*m+3)=24*m+5 := by unfold F;rw [if_pos (by omega)];omega
  have H3:F (24*m+5)=36*m+8 := by unfold F;rw [if_pos (by omega)];omega
  have H4:F (36*m+8)=18*m+4 := by unfold F;rw [if_neg (by omega)];omega
  have H5:F (18*m+4)=9*m+2 := by unfold F;rw [if_neg (by omega)];omega
  have R1:F (32*m+5)=48*m+8 := by unfold F;rw [if_pos (by omega)];omega
  have R2:F (48*m+8)=24*m+4 := by unfold F;rw [if_neg (by omega)];omega
  have R3:F (24*m+4)=12*m+2 := by unfold F;rw [if_neg (by omega)];omega
  have R4:F (12*m+2)=6*m+1 := by unfold F;rw [if_neg (by omega)];omega
  have R5:F (6*m+1)=9*m+2 := by unfold F;rw [if_pos (by omega)];omega
  rw [H1,H2,H3,H4,H5,R1,R2,R3,R4,R5]
theorem adjacentArbitraryHeight (n v : Nat) (phase:(3^n*v)%8=1) :
    orbit (4^n*(4*v)+2) (2*n+5)=orbit (4^n*(4*v)+1) (2*n+5) := by
  obtain ⟨L,R⟩:=adjacentRun n (4*v)
  let m := (3^n*v)/8
  have E:3^n*v=8*m+1 := by omega
  have E1:3^n*(4*v)+2=32*m+6 := by rw [show 3^n*(4*v)=4*(3^n*v) by ac_rfl,E];omega
  have E2:3^n*(4*v)+1=32*m+5 := by rw [show 3^n*(4*v)=4*(3^n*v) by ac_rfl,E];omega
  rw [add (4^n*(4*v)+2),add (4^n*(4*v)+1),L,R,E1,E2]
  exact adjacentMeet5 m
#print axioms adjacentArbitraryHeight
end RedV54
