import TailTerminalGap4CollapseResidue
namespace TailTerminalGap1Sharp
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Exit (x a b : Nat) : Prop :=
  (a=1 ∧ b=2) ∨ (b=27*a-1 ∧ a≤x) ∨
  (a=3*b+2 ∧ b<x ∧ b%3=2 ∧ 2*b≤x) ∨ (b=3*a-4 ∧ 8*a≤9*x+10)

theorem collapse (x : Nat) (hx : 1<x) (res : x%3=2) :
    ∃ k a b, orbit x k=a ∧ orbit (x-1) k=b ∧ 0<a ∧ 0<b ∧ Exit x a b := by
  by_cases even : x%2=0
  · let v := x/2-1
    have e : x=2+2*v := by unfold v; omega
    obtain ⟨L,R⟩ := TailTerminalGap3Collapse.gap1Even v
    obtain ⟨k,a,b,al,br,ap,bp,ex⟩ := TailTerminalGap3Residue.collapse (1+v) (by omega)
    refine ⟨1+k,a,b,?_,?_,ap,bp,?_⟩
    · rw [orbit_add,e,L,al]
    · rw [orbit_add,e,show 2+2*v-1=1+2*v by omega,R,show 2+3*v=3*(1+v)-1 by omega,br]
    unfold TailTerminalGap3Residue.Exit at ex
    rcases ex with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,by omega,h.2.2,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1,by omega⟩))
  · let v := x/2-1
    have e : x=3+2*v := by unfold v; omega
    obtain ⟨L,R⟩ := TailTerminalGap3Collapse.gap1Odd v
    refine ⟨1,5+3*v,1+v,?_,?_,by omega,by omega,Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))⟩
    · rwa [e]
    · rw [e,show 3+2*v-1=2+2*v by omega]; exact R
#print axioms collapse
end TailTerminalGap1Sharp
