import Base0A11855Fresh

namespace CollatzResidualBase0Rank0A11855

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)

def Remaining0 : Prop := Base0A11855.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0A11Cut205.Remaining0 ↔ Remaining0 :=
  ⟨fun old i admitted noFavor no443 no205 _ =>
      old i admitted noFavor no443 (fun hit => no205 ((Base0A11Cut205.support_iff i).mp hit)),
    Base0A11855Complete.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A11Cut205.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → i%256≠205 →
        i%512≠343 → Transfer i) :=
  convergence_iff_remaining

theorem fresh4951 :
    PriorAdmitted 4951 ∧ ¬Removed 4951 ∧ 4951%2048≠443 ∧ 4951%256≠205 ∧ 4951%512=343 :=
  Base0A11855Fresh.fresh4951

theorem pending2845 :
    PriorAdmitted 2845 ∧ ¬Removed 2845 ∧ 2845%2048≠443 ∧ 2845%256≠205 ∧ 2845%512≠343 := by
  obtain ⟨admitted,noFavor,no443,no205⟩ := CollatzResidualBase0Rank0A11Cut205.pending2845
  exact ⟨admitted,noFavor,no443,no205,by decide⟩

end CollatzResidualBase0Rank0A11855
