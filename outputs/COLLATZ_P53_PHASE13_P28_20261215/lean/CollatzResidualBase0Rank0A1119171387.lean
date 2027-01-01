import A111917Leaf
import A11Pays1387

namespace CollatzResidualBase0Rank0A1119171387

open CollatzCharacterBridge.CoberturaInverted
open A11OrderedRestoration
open CollatzResidualBase0Rank0A111431 (Outside Hit)

def Remaining0 : Prop := Outside JointHit

theorem remaining_iff : CollatzResidualBase0Rank0A111431.Remaining0 ↔ Remaining0 :=
  remaining_iff_ordered A111917Leaf.pays1917 A11Pays1387.pay1387

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0A111431.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A111431.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Outside JointHit :=
  convergence_iff_remaining

theorem exact_delta (i : Nat) :
    (Admitted i ∧ ¬Hit i ∧ JointHit i) ↔ Admitted i ∧ Rows i := by
  constructor
  · rintro ⟨admit, old, joint⟩
    exact ⟨admit, joint.resolve_left old⟩
  · rintro ⟨admit, row⟩
    refine ⟨admit, ?_, Or.inr row⟩
    intro hit
    have phase := CollatzResidualBase0Rank0A111431.support hit
    rcases row with row | row
    · exact (by omega : i%2048 ≠ 1917) row
    · exact (by omega : i%2048 ≠ 1387) row

theorem fresh2602250109 :
    Admitted 2602250109 ∧ ¬Hit 2602250109 ∧ JointHit 2602250109 :=
  (exact_delta _).mpr ⟨A11Pays1387.macroControlAdmitted, Or.inl (by unfold Row1917; decide)⟩

theorem row1387_control : Row1387 185707 := by
  unfold Row1387
  decide

theorem pending2845 : Admitted 2845 ∧ ¬JointHit 2845 :=
  A11OrderedRestoration.pending2845

end CollatzResidualBase0Rank0A1119171387
