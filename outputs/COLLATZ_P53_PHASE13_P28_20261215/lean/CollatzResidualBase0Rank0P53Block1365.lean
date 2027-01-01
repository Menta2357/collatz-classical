import P53Block1365

namespace CollatzResidualBase0Rank0P53Block1365

open CollatzCharacterBridge.CoberturaInverted
open A1563Clock (Live)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open P53Block1365 (Block)
open CollatzResidualBase0Rank0A111431 (Outside)

def Remaining0 : Prop := Outside (fun i => Block i ∨ (Old i ∨ Added i))

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0A1563P28Q37.Remaining0 :=
  A11OrderedRestoration.addBack P53Block1365.pays rem

theorem remaining_iff : CollatzResidualBase0Rank0A1563P28Q37.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inr h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1563P28Q37.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Outside (fun i => Block i ∨ (Old i ∨ Added i)) :=
  convergence_iff_remaining

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬(Old i ∨ Added i) ∧ (Block i ∨ (Old i ∨ Added i))) ↔
      Live i ∧ ¬(Old i ∨ Added i) ∧ Block i := by
  constructor
  · rintro ⟨hl, old, joint⟩
    exact ⟨hl, old, joint.resolve_right old⟩
  · rintro ⟨hl, old, block⟩
    exact ⟨hl, old, Or.inl block⟩

theorem witnesses :
    (Live 1365 ∧ ¬(Old 1365 ∨ Added 1365) ∧ Block 1365) ∧
    (Live 1049941 ∧ ¬(Old 1049941 ∨ Added 1049941) ∧ Block 1049941) ∧
    (Live 3147093 ∧ ¬(Old 3147093 ∨ Added 3147093) ∧ Block 3147093) := by
  obtain ⟨⟨ha, na⟩, ⟨hb, nb⟩, ⟨hc, nc⟩⟩ := P53Block1365.witnesses
  exact ⟨⟨ha, na, by unfold Block; decide⟩, ⟨hb, nb, by unfold Block; decide⟩,
    ⟨hc, nc, by unfold Block; decide⟩⟩

theorem pending3 : Live 3 ∧ ¬(Block 3 ∨ (Old 3 ∨ Added 3)) :=
  P53Block1365.pending3

end CollatzResidualBase0Rank0P53Block1365
