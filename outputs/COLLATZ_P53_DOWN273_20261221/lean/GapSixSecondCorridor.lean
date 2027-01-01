import GapSixExitAdjacency
namespace GapSixSecondCorridor
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem enter (t : Nat) :
    orbit (2+4*t) 2=2+3*t ∧ orbit (8+4*t) 2=2+t := by
  refine ⟨meet_sound ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) t,?_⟩
  have E := meet_sound ⟨8,4⟩ 2 ⟨2,1⟩ 0 (by decide +kernel) t
  change orbit (8+4*t) 2=2+1*t at E
  simpa only [Nat.one_mul] using E

theorem block (t : Nat) :
    orbit (2+12*t) 2=2+9*t ∧ orbit (2+4*t) 2=2+3*t :=
  ⟨meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) t,(enter t).1⟩

theorem jump (h d : Nat) :
    orbit (2+3*(4^h*d)) (2*h)=2+3*(3^h*d) ∧
    orbit (2+4^h*d) (2*h)=2+3^h*d := by
  induction h generalizing d with
  | zero => simp [orbit]
  | succ h ih =>
    have step := block (4^h*d)
    have ht := ih (3*d)
    have H4 : 4^(h+1)*d=4*(4^h*d) := by rw [Nat.pow_succ]; ac_rfl
    have H3 : 3^(h+1)*d=3^h*(3*d) := by rw [Nat.pow_succ,Nat.mul_assoc]
    have V : 3*(4^h*d)=4^h*(3*d) := by ac_rfl
    rw [H4,H3,show 3*(4*(4^h*d))=12*(4^h*d) by omega,
      show 2*(h+1)=2+2*h by omega,orbit_add,orbit_add,step.1,step.2]
    rw [show 9*(4^h*d)=3*(4^h*(3*d)) by rw [←V]; omega,V]
    exact ht

theorem direct (t : Nat) : orbit (32+192*t) 6=orbit (12+64*t) 6 :=
  meet_sound ⟨32,192⟩ 6 ⟨12,64⟩ 6 (by decide +kernel) t

theorem exit (h d q : Nat) (hex : 3^h*d=10+64*q) :
    orbit (2+4*(4^h*d)) (2+2*h+6)=orbit (8+4*(4^h*d)) (2+2*h+6) := by
  have E := enter (4^h*d)
  have J := jump h d
  rw [orbit_add,orbit_add,orbit_add,orbit_add,E.1,E.2,J.1,J.2,hex,
    show 2+3*(10+64*q)=32+192*q by omega,show 2+(10+64*q)=12+64*q by omega]
  exact direct q

#print axioms jump
#print axioms exit
end GapSixSecondCorridor
