import CollatzResidualBase0Inversion95
import Base0Exterior6
import Base0Phase84

namespace CollatzResidualBase0Six84

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed)
open CollatzResidualBase0Inversion95 (Nexo Monks)

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → Transfer i

theorem nexo_in_phase84 {i : Nat} (covered : Nexo i) : i%128=84 := by
  obtain ⟨t,rfl⟩ := covered
  omega

theorem monks_in_phase84 {i : Nat} (covered : Monks i) : i%128=84 := by
  obtain ⟨t,rfl⟩ := covered
  omega

theorem six_disjoint_phase84 (j : Nat) : (6+96*j)%128≠84 := by omega

theorem restoreOutside6 (rem : Remaining0) : Base0Exterior6.Outside6 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix
  by_cases phase : i%128=84
  · exact Base0Phase84.transferOfPhase rem i phase eligible.1
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix phase

theorem restore (rem : Remaining0) : CollatzResidualBase0Inversion95.Remaining0 := by
  have outside6 := restoreOutside6 rem
  intro i low eligible outside no15 noDirect noNexo noMonks
  by_cases member : ∃ j, i=6+96*j
  · exact Base0Exterior6.transfer_class outside6 i member
  · exact outside6 i low eligible outside no15 noDirect noNexo noMonks member

theorem remaining_iff : CollatzResidualBase0Inversion95.Remaining0 ↔ Remaining0 := by
  constructor
  · exact fun old i low eligible outside no15 noDirect noNexo noMonks _ _ =>
      old i low eligible outside no15 noDirect noNexo noMonks
  · exact restore

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Inversion95.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬CollatzResidualBase0W768Complete.Removed i →
        i%32≠15 → ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → Transfer i) :=
  convergence_iff_remaining

end CollatzResidualBase0Six84
