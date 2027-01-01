import R23Label205Closure

namespace CollatzResidualBase0Rank0P53R23Even
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)
open Nexo51EightCuts (Covered)
open R23Label205 (Family)

def Remaining0 : Prop := R23Label205.RemainingR23

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase51.Remaining0 ↔ Remaining0 :=
  R23Label205Closure.residual_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase51.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase51.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬Added135 i ∧ ¬Covered i ∧ ¬Joint51.Extra i ∧ (Joint51.Extra i ∨ Family i)) ↔
      Live i ∧ ¬Added135 i ∧ ¬Covered i ∧ ¬Joint51.Extra i ∧ Family i := by
  constructor
  · rintro ⟨hl,ha,hc,he,h⟩
    exact ⟨hl,ha,hc,he,h.resolve_left he⟩
  · rintro ⟨hl,ha,hc,he,h⟩
    exact ⟨hl,ha,hc,he,Or.inr h⟩

theorem stillOpen (v : Nat) :
    let i := Adaptive51.origin (2+55296*v)
    Live i ∧ ¬Added135 i ∧ ¬Covered i ∧ ¬(Joint51.Extra i ∨ Family i) := by
  dsimp only
  obtain ⟨hl,ha,hc,he⟩ := CollatzResidualBase0Rank0P53Phase51.stillOpen v
  refine ⟨hl,ha,hc,?_⟩
  rintro (h | ⟨w,e⟩)
  · exact he h
  · unfold Adaptive51.origin R23Label205.a R23EvenRule.a at e
    omega
end CollatzResidualBase0Rank0P53R23Even
