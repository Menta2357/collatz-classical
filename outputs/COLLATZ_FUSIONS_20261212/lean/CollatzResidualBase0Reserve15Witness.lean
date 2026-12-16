import Base0Reserve15Witness
import CollatzResidualBase0OrdersNoReserve

namespace CollatzResidualBase0Reserve15Witness
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0WholeQ (Outside)

def Added (i : Nat) : Prop := ∃ j, i = Base0Reserve15Witness.orig j

def Covered0 (i : Nat) : Prop :=
  CollatzResidualBase0OrdersNoReserve.Covered0 i ∨ Added i

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  rcases h with old | ⟨j,rfl⟩
  · exact CollatzResidualBase0OrdersNoReserve.support old
  · rw [(Base0Reserve15Witness.historical j).1]
    omega

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible (fun c => out (support c))

theorem remaining_iff : CollatzResidualBase0OrdersNoReserve.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible free
    exact old i rank eligible (fun c => free (Or.inl c))
  · intro rest i rank eligible free
    by_cases h : Added i
    · obtain ⟨j,rfl⟩ := h
      exact Base0Reserve15Witness.transfer (outside rest) j
    · exact rest i rank eligible (fun c => c.elim free h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0OrdersNoReserve.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0Reserve15Witness

