import Base0Reserve15Whole
import CollatzResidualBase0Reserve15Witness

namespace CollatzResidualBase0Reserve15Whole
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Reserve15Witness (Outside)
set_option maxHeartbeats 0

def Added (i : Nat) : Prop := ∃ r, i = Base0Reserve15Whole.orig r

def Covered0 (i : Nat) : Prop :=
  CollatzResidualBase0OrdersNoReserve.Covered0 i ∨ Added i

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  rcases h with old | ⟨r,rfl⟩
  · exact CollatzResidualBase0OrdersNoReserve.support old
  · rw [(Base0Reserve15Whole.historical r).1]
    omega

theorem witness_subsumed {i : Nat} (h : CollatzResidualBase0Reserve15Witness.Added i) :
    Added i := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨4+2^162*j, Base0Reserve15Whole.witness_subsumed j⟩

theorem strict_over_witness :
    Added (Base0Reserve15Whole.orig 0) ∧
    ¬ CollatzResidualBase0Reserve15Witness.Added (Base0Reserve15Whole.orig 0) := by
  refine ⟨⟨0,rfl⟩,?_⟩
  rintro ⟨j,h⟩
  unfold Base0Reserve15Whole.orig Base0Reserve15Witness.orig at h
  omega

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible (fun c => out (support c))

theorem remaining_iff : CollatzResidualBase0Reserve15Witness.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible free
    apply old i rank eligible
    intro h
    rcases h with h | h
    · exact free (Or.inl h)
    · exact free (Or.inr (witness_subsumed h))
  · intro rest i rank eligible free
    by_cases h : Added i
    · obtain ⟨r,rfl⟩ := h
      exact Base0Reserve15Whole.transfer (outside rest) r
    · exact rest i rank eligible (fun c => c.elim (fun d => free (Or.inl d)) h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Reserve15Witness.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0Reserve15Whole
