import A1563Q37Transfer

namespace A1563Q37

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open A1563Clock (Reserve)

def Family (i : Nat) : Prop := ∃ v, i=a v

theorem support {i : Nat} (h : Family i) : i%2048=1563 := by
  obtain ⟨v,rfl⟩ := h
  unfold a
  simp [Nat.add_mod,Nat.mul_mod]

def LocalExterior : Prop :=
  Outside (fun i => (A1563J49.Old i ∨ A1563J49.Family i) ∨ Family i)

/-- The new exterior still pays all admissible indices outside the entire 1563 phase. -/
theorem reserve_of_local (rem : LocalExterior) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with oldOr | q37
  · rcases oldOr with ((old | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49
    · exact Or.inl old
    · exact Or.inr (A1563Clock.support hit)
    · exact Or.inr (A1563Cut47.support row)
    · exact Or.inr (A1563H4.support h4)
    · exact Or.inr (A1563Cut36.support h36)
    · exact Or.inr (A1563Cut34.support p34)
    · exact Or.inr (A1563P53J33Adapter.support j33)
    · exact Or.inr (A1563J49.support j49)
  · exact Or.inr (support q37)

theorem transferLocal (rem : LocalExterior) (v : Nat) : Transfer (a v) :=
  transferFamily (reserve_of_local rem) v

/-- Restore precisely Q37 to the integrated J49 residual; no global 1563 claim. -/
theorem restore (rem : LocalExterior) :
    CollatzResidualBase0Rank0A1563J49.Remaining0 := by
  change Outside (fun i => A1563J49.Old i ∨ A1563J49.Family i)
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases hit : Family i
  · obtain ⟨v,rfl⟩ := hit
    exact transferLocal rem v
  · exact rem i prior nf n443 n205 n343 n38 (by
      rintro (old | fresh)
      · exact notOld old
      · exact hit fresh)

theorem local_iff :
    CollatzResidualBase0Rank0A1563J49.Remaining0 ↔ LocalExterior :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h),restore⟩

end A1563Q37
