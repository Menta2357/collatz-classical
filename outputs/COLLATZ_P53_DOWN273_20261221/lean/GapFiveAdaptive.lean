import GapSmallTemplates
namespace GapFiveAdaptive
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem block (t : Nat) : orbit (6+8*t) 3=8+9*t ∧ orbit (11+8*t) 3=13+9*t :=
  ⟨meet_sound ⟨6,8⟩ 3 ⟨8,9⟩ 0 (by decide +kernel) t,
    meet_sound ⟨11,8⟩ 3 ⟨13,9⟩ 0 (by decide +kernel) t⟩

theorem blockShift (d : Nat) (hd : 2≤d) :
    orbit (8*d-10) 3=9*d-10 ∧ orbit (8*d-5) 3=9*d-5 := by
  have h := block (d-2)
  have he : 6+8*(d-2)=8*d-10 := by omega
  have hf : 11+8*(d-2)=8*d-5 := by omega
  refine ⟨?_,?_⟩
  · rw [←he,h.1]; omega
  · rw [←hf,h.2]; omega

theorem jump (h d : Nat) (hd : 2≤d) :
    orbit (8^h*d-10) (3*h)=9^h*d-10 ∧
    orbit (8^h*d-5) (3*h)=9^h*d-5 := by
  induction h generalizing d with
  | zero => simp [orbit]
  | succ h ih =>
    have hd' : 2≤8^h*d := by
      have hp : (0:Nat)<8^h := Nat.pow_pos (by decide)
      exact Nat.le_trans hd (by simpa using Nat.mul_le_mul_right d (show 1≤8^h by omega))
    have step := blockShift (8^h*d) hd'
    have hnext := ih (9*d) (by omega)
    have h8 : 8^(h+1)*d=8*(8^h*d) := by rw [Nat.pow_succ]; ac_rfl
    have hc : 9*(8^h*d)=8^h*(9*d) := by ac_rfl
    have h9 : 9^h*(9*d)=9^(h+1)*d := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [show 3*(h+1)=3+3*h by omega,h8,orbit_add,orbit_add,step.1,step.2,hc,hnext.1,hnext.2,h9]
    exact ⟨rfl,rfl⟩

theorem exit32 (h d v : Nat) (hd : 2≤d) (ok : 9^h*d=26+32*v) :
    orbit (8^h*d-10) (3*h+5)=orbit (8^h*d-5) (3*h+5) := by
  have hj := jump h d hd
  rw [orbit_add,orbit_add,hj.1,hj.2,ok,
      show 26+32*v-10=16+32*v by omega,
      show 26+32*v-5=21+32*v by omega]
  exact GapSmallTemplates.gapFive32 v

theorem exit64 (h d v : Nat) (hd : 2≤d) (ok : 9^h*d=18+64*v) :
    orbit (8^h*d-10) (3*h+6)=orbit (8^h*d-5) (3*h+6) := by
  have hj := jump h d hd
  rw [orbit_add,orbit_add,hj.1,hj.2,ok,
      show 18+64*v-10=8+64*v by omega,
      show 18+64*v-5=13+64*v by omega]
  exact GapSmallTemplates.gapFive64 v

theorem early (t : Nat) :
    orbit (3545924522052593+8784688302705024*t) 7=249322817956823+617673396283947*t ∧
    orbit (393991613561405+976076478078336*t) 7=249322817956828+617673396283947*t :=
  ⟨meet_sound ⟨3545924522052593,8784688302705024⟩ 7 ⟨249322817956823,617673396283947⟩ 0 (by decide +kernel) t,
   meet_sound ⟨393991613561405,976076478078336⟩ 7 ⟨249322817956828,617673396283947⟩ 0 (by decide +kernel) t⟩

#print axioms jump
#print axioms exit32
#print axioms exit64
#print axioms early
end GapFiveAdaptive
