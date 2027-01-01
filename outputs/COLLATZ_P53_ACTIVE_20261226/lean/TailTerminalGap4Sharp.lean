import TailTerminalGap4Router
namespace TailTerminalGap4Sharp
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailTerminalGap4Router (r0 r1 r2 r3 r5 r6 r7)
set_option maxHeartbeats 1500000
def Exit (x a b : Nat) : Prop :=
  (b=a-1 ∧ 4*a=x) ∨ (b=3*a-4 ∧ 8*a≤3*x+2) ∨
  (a=3*b+5 ∧ b<x) ∨ (b=3*a-13 ∧ 8*a=9*x+5) ∨
  (a=3*b+14 ∧ 8*b+31=9*x)

theorem router (x : Nat) (hx : 4<x) :
    ∃ k a b, k≤3 ∧ orbit x k=a ∧ orbit (x-4) k=b ∧ 0<a ∧ 0<b ∧ Exit x a b := by
  have E : x%4=0 ∨ x%8=5 ∨ x%8=2 ∨ x%8=1 ∨ x%8=6 ∨ x%8=3 ∨ x%8=7 := by omega
  rcases E with H|H|H|H|H|H|H
  · let v := x/4-2
    have e : x=8+4*v := by unfold v; omega
    obtain ⟨L,R⟩ := r0 v
    refine ⟨2,2+v,1+v,by decide,?_,?_,by omega,by omega,Or.inl ⟨by omega,by omega⟩⟩
    · rwa [e]
    · rw [e,show 8+4*v-4=4+4*v by omega]; exact R
  · let v := x/8
    have e : x=5+8*v := by unfold v; omega
    obtain ⟨L,R⟩ := r5 v
    refine ⟨3,2+3*v,2+9*v,by decide,?_,?_,by omega,by omega,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩
    · rwa [e]
    · rw [e,show 5+8*v-4=1+8*v by omega]; exact R
  · let v := x/8-1
    have e : x=10+8*v := by unfold v; omega
    obtain ⟨L,R⟩ := r2 v
    refine ⟨3,4+3*v,8+9*v,by decide,?_,?_,by omega,by omega,Or.inr (Or.inl ⟨by omega,by omega⟩)⟩
    · rwa [e]
    · rw [e,show 10+8*v-4=6+8*v by omega]; exact R
  · let v := x/8-1
    have e : x=9+8*v := by unfold v; omega
    obtain ⟨L,R⟩ := r1 v
    refine ⟨3,11+9*v,2+3*v,by decide,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
    · rwa [e]
    · rw [e,show 9+8*v-4=5+8*v by omega]; exact R
  · let v := x/8
    have e : x=6+8*v := by unfold v; omega
    obtain ⟨L,R⟩ := r6 v
    refine ⟨3,8+9*v,1+3*v,by decide,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩
    · rwa [e]
    · rw [e,show 6+8*v-4=2+8*v by omega]; exact R
  · let v := x/8-1
    have e : x=11+8*v := by unfold v; omega
    obtain ⟨L,R⟩ := r3 v
    refine ⟨3,13+9*v,26+27*v,by decide,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))⟩
    · rwa [e]
    · rw [e,show 11+8*v-4=7+8*v by omega]; exact R
  · let v := x/8
    have e : x=7+8*v := by unfold v; omega
    obtain ⟨L,R⟩ := r7 v
    refine ⟨3,26+27*v,4+9*v,by decide,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))⟩
    · rwa [e]
    · rw [e,show 7+8*v-4=3+8*v by omega]; exact R
#print axioms router
end TailTerminalGap4Sharp
