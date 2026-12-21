import R107Reduced

namespace CollatzResidualBase0Rank0R107Added135
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live NewDown)
open R107Adaptive (Added135 index61 parameter leaf separated)

def Remaining0 : Prop := R107Adaptive.Reduced

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase55_57_69.Remaining0 ↔ Remaining0 :=
  R107Adaptive.reduced_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase55_57_69.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase55_57_69.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬(Live i ∧ ¬Added135 i)) ↔ Live i ∧ Added135 i := by
  constructor
  · rintro ⟨hl,hn⟩
    exact ⟨hl, Classical.byContradiction (fun h => hn ⟨hl,h⟩)⟩
  · rintro ⟨hl,ha⟩
    exact ⟨hl,fun h => h.2 ha⟩

theorem fresh (u : Nat) :
    Live (index61 (parameter u)) ∧ Added135 (index61 (parameter u)) ∧
      separated (index61 (parameter u)) :=
  R107Adaptive.fresh u

theorem retainedLeaf (u : Nat) :
    Live (leaf (parameter u)) ∧ ¬Added135 (leaf (parameter u)) ∧
      NewDown (index61 (parameter u)) (leaf (parameter u)) :=
  ⟨R107Adaptive.liveLeaf _, R107Adaptive.kept _, R107Adaptive.price _⟩

end CollatzResidualBase0Rank0R107Added135
