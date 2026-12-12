import K2Transfer16
import RankOne65Descent

namespace K2LowResidual

open CollatzCharacterBridge.CoberturaInverted
open VecinosResiduals K2Transfer16

theorem source_in_base65 (s : Nat) : LowRank (u s) ∧ Eligible65 (u s) := by
  have eq : u s = 308+324*(28312705+115964116992*s) := by
    unfold u
    omega
  rw [eq]
  exact rankOne65Eligible _

theorem first_in_base0 (s : Nat) : LowRank (p s) ∧ Eligible0 (p s) := by
  have mod8 : p s%8=0 := by unfold p; omega
  have phase : (p s+1)%3=1 := by unfold p; omega
  constructor
  · exact ⟨1,483749125+1981355655168*s,by decide,by omega,by unfold p; omega⟩
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨m,hm⟩
      omega
    · rintro ⟨m,hm⟩
      omega
    · rintro (⟨a,k,c,atIndex,reserve,_⟩ | ⟨a,_,_,atIndex,_,_⟩)
      · rw [Nat.mul_assoc] at reserve
        have even : a%2=0 := by omega
        omega
      · omega

theorem second_in_base0 (s : Nat) : LowRank (v s) ∧ Eligible0 (v s) := by
  have mod4 : v s%4=2 := by unfold v; omega
  have phase : (v s+1)%3=1 := by unfold v; omega
  constructor
  · refine ⟨4,544217765+2229025112064*s,by decide,by omega,?_⟩
    unfold v
    simp only [Nat.reducePow]
    omega
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨m,hm⟩
      omega
    · rintro ⟨m,hm⟩
      omega
    · rintro (⟨a,_,_,atIndex,_,_⟩ | ⟨a,_,_,atIndex,_,_⟩) <;> omega

/-- This edge consumes only the smaller indices that are already in LowResidual0. -/
theorem transfer_of_smaller_base0 (s : Nat)
    (smaller : ∀ i, i<u s → LowRank i → Eligible0 i → Transfer i) :
    Transfer (u s) := by
  intro hx
  obtain ⟨hp,hv,_⟩ := indices s
  obtain ⟨rankP,phaseP⟩ := first_in_base0 s
  obtain ⟨rankV,phaseV⟩ := second_in_base0 s
  exact edge s hx (smaller _ (Nat.lt_trans hp hv) rankP phaseP)
    (smaller _ hv rankV phaseV)

/-- Only the as yet unconsumed Base65 indices of low rank. -/
def RemainingLowResidual65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = u s) → Transfer i

theorem restore_low65 (base0 : LowResidual0) (remaining : RemainingLowResidual65) :
    LowResidual65 := by
  intro i rank phase
  by_cases covered : ∃ s, i = u s
  · obtain ⟨s,rfl⟩ := covered
    exact transfer_of_smaller_base0 s (fun j _ => base0 j)
  · exact remaining i rank phase covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (LowResidual0 ∧ RemainingLowResidual65) := by
  constructor
  · intro convergence
    obtain ⟨base0,base65⟩ := convergenceIffLowResiduals.mp convergence
    exact ⟨base0,fun i rank phase _ => base65 i rank phase⟩
  · rintro ⟨base0,remaining⟩
    exact convergenceIffLowResiduals.mpr ⟨base0,restore_low65 base0 remaining⟩

end K2LowResidual
