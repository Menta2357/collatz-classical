import Stress51TwoCuts
import Stress51Expand27
import Stress51AdaptiveH6

namespace Nexo51ThreeCuts
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)
open Nexo51Shadow (AddedShadow)
open Nexo51Expand205 (AddedExpand205)
open Nexo51Expand27 (Added27)

def Residual : Prop :=
  ∀ i, Live i → ¬Added135 i → ¬AddedShadow i → ¬AddedExpand205 i → ¬Added27 i → Transfer i

private theorem phaseShadow {i : Nat} (h : AddedShadow i) : i%2048=51 := by
  obtain ⟨t,rfl⟩ := h
  unfold Nexo51Shadow.a
  omega

private theorem phase205 {i : Nat} (h : AddedExpand205 i) : i%2048=51 := by
  obtain ⟨t,rfl⟩ := h
  unfold Nexo51Expand205.a
  omega

theorem thirdDisjoint (i : Nat) (h27 : Added27 i) : ¬AddedShadow i ∧ ¬AddedExpand205 i := by
  obtain ⟨u,hu⟩ := h27
  constructor
  · intro hs
    obtain ⟨t,ht⟩ := hs
    have hh := congrArg (fun x : Nat => x%4294967296) (ht.symm.trans hu)
    change Nexo51Shadow.a t % 4294967296 = Nexo51Expand27.a u % 4294967296 at hh
    unfold Nexo51Shadow.a Nexo51Expand27.a at hh
    omega
  · intro he
    obtain ⟨t,ht⟩ := he
    have hh := congrArg (fun x : Nat => x%4294967296) (ht.symm.trans hu)
    change Nexo51Expand205.a t % 4294967296 = Nexo51Expand27.a u % 4294967296 at hh
    unfold Nexo51Expand205.a Nexo51Expand27.a at hh
    omega

theorem subsumesH6 (i : Nat) (h6 : Nexo51AdaptiveH6.AddedH6 i) : AddedShadow i := by
  obtain ⟨u,rfl⟩ := h6
  refine ⟨21232+8589934592*u,?_⟩
  unfold Nexo51AdaptiveH6.a Nexo51Shadow.a
  omega

theorem residual_iff :
    CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _ _ _
    exact h i hi h135
  · intro h
    apply Nexo51TwoCuts.residual_iff.mpr
    intro i hi h135 hs he
    by_cases h27 : Added27 i
    · obtain ⟨u,rfl⟩ := h27
      apply Nexo51Expand27.transfer27 u
      · exact h _ (Nexo51Expand27.liveC u) (Nexo51Expand27.keptC u)
          (fun hc => by have hp := phaseShadow hc; unfold Nexo51Expand27.c at hp; omega)
          (fun hc => by have hp := phase205 hc; unfold Nexo51Expand27.c at hp; omega)
          (Nexo51Expand27.outsideC u)
      · by_cases even : u%2=0
        · exact Base0Direct27.transfer _ (Nexo51Expand27.directZeven u even)
        · exact h _ (Nexo51Expand27.liveZodd u (by omega)) (Nexo51Expand27.keptZ u)
            (fun hz => by have hp := phaseShadow hz; unfold Nexo51Expand27.z at hp; omega)
            (fun hz => by have hp := phase205 hz; unfold Nexo51Expand27.z at hp; omega)
            (Nexo51Expand27.outsideZ u)
    · exact h i hi h135 hs he h27

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51ThreeCuts
