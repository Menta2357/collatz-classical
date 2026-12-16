import A797Restore

namespace CollatzResidualBase0Rank0A11797

open CollatzCharacterBridge.CoberturaInverted
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Exterior797 Phase797)

def Remaining0 : Prop := Exterior797

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0A1119171387.Remaining0 :=
  A797Restore.restore rem

theorem remaining_iff : CollatzResidualBase0Rank0A1119171387.Remaining0 ↔ Remaining0 :=
  A797Restore.remaining_iff

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1119171387.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      CollatzResidualBase0Rank0A111431.Outside (fun i => JointHit i ∨ Phase797 i) :=
  convergence_iff_remaining

theorem exact_delta (i : Nat) :
    (Admitted i ∧ ¬JointHit i ∧ (JointHit i ∨ Phase797 i)) ↔
      Admitted i ∧ ¬JointHit i ∧ Phase797 i := by
  constructor
  · rintro ⟨admit, old, joint⟩
    exact ⟨admit, old, joint.resolve_left old⟩
  · rintro ⟨admit, old, phase⟩
    exact ⟨admit, old, Or.inr phase⟩

theorem fresh2845 : Admitted 2845 ∧ ¬JointHit 2845 ∧ Phase797 2845 :=
  A797Restore.fresh2845

end CollatzResidualBase0Rank0A11797
