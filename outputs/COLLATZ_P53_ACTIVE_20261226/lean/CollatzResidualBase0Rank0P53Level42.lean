import Adapt2065
import CollatzResidualBase0Rank0P53Blind2

namespace CollatzResidualBase0Rank0P53Level42
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop :=
  CentralBridge.Rest (fun i => Blind2.Removed i ∨ Adapt2065.Level42 i)

theorem isolated : RankedUnion.Solves Blind2.Removed Adapt2065.Level42 := by
  intro i domain live _old lower
  have fresh := Adapt2065.fresh i domain
  exact Adapt2065.joint i domain live (fun base => fresh.2 (Or.inl base))
    (fun j hj outside down => lower j hj (fun h => outside (Or.inl h)) down)

theorem remaining_iff : CollatzResidualBase0Rank0P53Blind2.Remaining0 ↔ Remaining0 :=
  RankedUnion.cut isolated

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Blind2.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Blind2.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬Blind2.Removed i ∧
      (Blind2.Removed i ∨ Adapt2065.Level42 i)) ↔ Adapt2065.Level42 i := by
  constructor
  · rintro ⟨_,old,h⟩
    exact h.resolve_left old
  · intro h
    obtain ⟨live,old⟩ := Adapt2065.fresh i h
    exact ⟨live,fun hb => old (Or.inl (Or.inl hb)),Or.inr h⟩
end CollatzResidualBase0Rank0P53Level42
