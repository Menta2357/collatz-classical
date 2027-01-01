import Stress51Shadow
import Stress51Expand205

namespace Nexo51TwoCuts
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)
open Nexo51Shadow (AddedShadow)
open Nexo51Expand205 (AddedExpand205)

def Residual : Prop :=
  ∀ i, Live i → ¬Added135 i → ¬AddedShadow i → ¬AddedExpand205 i → Transfer i

theorem disjoint (i : Nat) : ¬(AddedShadow i ∧ AddedExpand205 i) := by
  rintro ⟨⟨t,ht⟩,⟨u,hu⟩⟩
  have hh := congrArg (fun x : Nat => x%4294967296) (ht.symm.trans hu)
  change Nexo51Shadow.a t % 4294967296 = Nexo51Expand205.a u % 4294967296 at hh
  unfold Nexo51Shadow.a Nexo51Expand205.a at hh
  omega

private theorem shadowPhase {i : Nat} (h : AddedShadow i) : i%2048=51 := by
  obtain ⟨u,rfl⟩ := h
  unfold Nexo51Shadow.a
  omega

theorem residual_iff :
    CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _ _
    exact h i hi h135
  · intro h
    apply Nexo51Shadow.residual_iff.mpr
    intro i hi h135 hsh
    by_cases he : AddedExpand205 i
    · obtain ⟨u,rfl⟩ := he
      apply Nexo51Expand205.transfer205 u
      · exact h _ (Nexo51Expand205.liveC u) (Nexo51Expand205.keptC u)
          (fun hc => by have hp := shadowPhase hc; unfold Nexo51Expand205.c at hp; omega)
          (Nexo51Expand205.outsideC u)
      · exact h _ (Nexo51Expand205.liveZ u) (Nexo51Expand205.keptZ u)
          (fun hz => by have hp := shadowPhase hz; unfold Nexo51Expand205.z at hp; omega)
          (Nexo51Expand205.outsideZ u)
    · exact h i hi h135 hsh he

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51TwoCuts
