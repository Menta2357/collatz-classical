import Base0A11443

namespace CollatzResidualBase0Rank0A11443

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)

def Remaining0 : Prop := Base0A11443.Remaining0

def NewlyRemoved (i : Nat) : Prop :=
  PriorAdmitted i ∧ ¬Removed i ∧ i%2048=443

theorem disjoint {i : Nat} (hit : NewlyRemoved i) : ¬Removed i := hit.2.1

theorem remaining_iff : CollatzResidualBase0Rank0A11Favorable.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i admitted noFavor _
    obtain ⟨odd,eligible,no15,direct,no45,no103,noOld,noQ0,noQ3,noQ6,
      noD17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,noReserve,
      no58,noQ12,noPrior,noH4,noH3,no59,no1,no63,no117⟩ := admitted
    exact old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117 noFavor
  · exact Base0A11443.restore

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A11Favorable.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → Transfer i) :=
  convergence_iff_remaining

theorem fresh4539 : NewlyRemoved 4539 := Base0A11443.fresh4539

theorem pending973 : PriorAdmitted 973 ∧ ¬Removed 973 ∧ 973%2048≠443 := by
  obtain ⟨admitted,noFavor⟩ := CollatzResidualBase0Rank0A11Favorable.pending973
  exact ⟨admitted,noFavor,by decide⟩

end CollatzResidualBase0Rank0A11443
