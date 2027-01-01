import AdaptiveOddRun
namespace RedV54
open AdaptiveOddRun
theorem return3 (v : Nat) (hv:2≤v) :
    orbit (8*v-7) 3=9*v-7 ∧ orbit (8*v-10) 3=9*v-10 := by
  constructor
  · change F (F (F (8*v-7)))=9*v-7
    have H1:F (8*v-7)=12*v-10 := by unfold F;rw [if_pos (by omega)];omega
    have H2:F (12*v-10)=6*v-5 := by unfold F;rw [if_neg (by omega)];omega
    have H3:F (6*v-5)=9*v-7 := by unfold F;rw [if_pos (by omega)];omega
    rw [H1,H2,H3]
  · change F (F (F (8*v-10)))=9*v-10
    have H1:F (8*v-10)=4*v-5 := by unfold F;rw [if_neg (by omega)];omega
    have H2:F (4*v-5)=6*v-7 := by unfold F;rw [if_pos (by omega)];omega
    have H3:F (6*v-7)=9*v-10 := by unfold F;rw [if_pos (by omega)];omega
    rw [H1,H2,H3]
theorem exit3 (v : Nat) :
    orbit (8*v+5) 3=3*v+2 ∧ orbit (8*v+2) 3=3*v+1 := by
  constructor
  · change F (F (F (8*v+5)))=3*v+2
    have H1:F (8*v+5)=12*v+8 := by unfold F;rw [if_pos (by omega)];omega
    have H2:F (12*v+8)=6*v+4 := by unfold F;rw [if_neg (by omega)];omega
    have H3:F (6*v+4)=3*v+2 := by unfold F;rw [if_neg (by omega)];omega
    rw [H1,H2,H3]
  · change F (F (F (8*v+2)))=3*v+1
    have H1:F (8*v+2)=4*v+1 := by unfold F;rw [if_neg (by omega)];omega
    have H2:F (4*v+1)=6*v+2 := by unfold F;rw [if_pos (by omega)];omega
    have H3:F (6*v+2)=3*v+1 := by unfold F;rw [if_neg (by omega)];omega
    rw [H1,H2,H3]
theorem run (j c : Nat) (hc:2≤c) :
    orbit (8^j*c-7) (3*j)=9^j*c-7 ∧
    orbit (8^j*c-10) (3*j)=9^j*c-10 := by
  induction j generalizing c with
  | zero => simp [orbit]
  | succ j ih =>
    have hp:0<8^j := Nat.pow_pos (by decide)
    have hv:2≤8^j*c := by
      exact Nat.le_trans hc (Nat.le_mul_of_pos_left _ hp)
    have E8:8^(j+1)*c=8*(8^j*c) := by rw [Nat.pow_succ];ac_rfl
    have E9:9^(j+1)*c=9^j*(9*c) := by rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨L,R⟩:=return3 (8^j*c) hv
    obtain ⟨IL,IR⟩:=ih (9*c) (by omega)
    rw [E8,E9,show 3*(j+1)=3+3*j by omega]
    constructor
    · rw [add,L,show 9*(8^j*c)=8^j*(9*c) by ac_rfl,IL]
    · rw [add,R,show 9*(8^j*c)=8^j*(9*c) by ac_rfl,IR]
theorem toAdjacent (j v : Nat) (hv:v%2=1) (pos:12≤9^j*(4*v)) :
    ∃ r : Nat, orbit (8^j*(4*v)-7) (3*j+3)=3*r+2 ∧
      orbit (8^j*(4*v)-10) (3*j+3)=3*r+1 := by
  have P0 : ∀ n : Nat, 9^n%8=1 := by
    intro n
    induction n with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have P:=P0 j
  have H: (9^j*(4*v))%8=4 := by
    rw [Nat.mul_mod,P,Nat.one_mul,Nat.mod_mod,Nat.mul_mod]
    have V:v%8%2=1 := by omega
    omega
  let r:Nat := (9^j*(4*v)-12)/8
  have E:9^j*(4*v)=8*r+12 := by dsimp [r];omega
  obtain ⟨L,R⟩:=run j (4*v) (by omega)
  obtain ⟨S,T⟩:=exit3 r
  refine ⟨r,?_,?_⟩
  · rw [add,L,E,show 8*r+12-7=8*r+5 by omega,S]
  · rw [add,R,E,show 8*r+12-10=8*r+2 by omega,T]
#print axioms return3
#print axioms toAdjacent
end RedV54
