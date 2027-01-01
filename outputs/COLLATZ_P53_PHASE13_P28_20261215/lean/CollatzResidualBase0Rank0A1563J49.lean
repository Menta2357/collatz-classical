import A1563J49

namespace CollatzResidualBase0Rank0A1563J49

open CollatzCharacterBridge.CoberturaInverted
open A1563Clock (Live Reserve)
open A1563J49 (Old Family LocalExterior)
open CollatzResidualBase0Rank0A111431 (Outside)

def Remaining0 : Prop := LocalExterior

theorem reserve_of_remaining (rem : Remaining0) : Reserve :=
  A1563J49.reserve_of_local rem

theorem remaining_iff : CollatzResidualBase0Rank0A1563J33P34.Remaining0 ↔ Remaining0 :=
  A1563J49.local_iff

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1563J33P34.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Outside (fun i => Old i ∨ Family i) :=
  convergence_iff_remaining

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬Old i ∧ (Old i ∨ Family i)) ↔ Live i ∧ ¬Old i ∧ Family i := by
  constructor
  · rintro ⟨hl, old, joint⟩
    exact ⟨hl, old, joint.resolve_left old⟩
  · rintro ⟨hl, old, family⟩
    exact ⟨hl, old, Or.inr family⟩

theorem fresh0 : Live (A1563J49.a 0) ∧ ¬Old (A1563J49.a 0) ∧ Family (A1563J49.a 0) :=
  A1563J49.fresh0

theorem pending3 : Live 3 ∧ ¬(Old 3 ∨ Family 3) :=
  A1563J49.pending3

end CollatzResidualBase0Rank0A1563J49
