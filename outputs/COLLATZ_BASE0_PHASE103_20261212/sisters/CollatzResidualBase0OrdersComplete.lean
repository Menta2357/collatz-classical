import CollatzResidualBase0SisterPhases
import CollatzResidualBase0Phase103

namespace CollatzResidualBase0OrdersComplete
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Regional574
open Base0Reserve15Witness (Outside)
set_option maxHeartbeats 0

def Full (t : Nat) : Prop := t%1024=620 ∧ t%8192≠6764
def Added (i : Nat) : Prop := ∃ t, Full t ∧ i=w t
def Covered0 (i : Nat) : Prop := CollatzResidualBase0SisterPhases.Covered0 i ∨ Added i
def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  rcases h with old | ⟨t,_,rfl⟩
  · exact CollatzResidualBase0SisterPhases.support old
  · unfold w; omega

theorem full_transfer (base : Outside) {t : Nat} (h : Full t) : Transfer (w t) := by
  have hh := (CollatzResidualBase0SisterPhases.six_exact t).mpr h
  rcases hh with hh | hh
  · exact CollatzResidualBase0SisterPhases.five_transfer base hh
  · have eq : t = Base0Phase103.t (t/4096) := by unfold Base0Phase103.t; omega
    exact CollatzResidualBase0Phase103.phase_transfer base ((Base0Phase103.phase_iff t).mpr ⟨_,eq⟩)

theorem historical_complement {t : Nat} (h : t%1024=620) :
    ¬Full t ↔ (1884+2187*t)%8192=0 := by
  rw [CollatzResidualBase0SisterPhases.high_iff t h]
  unfold Full
  simp [h]

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible (fun c => out (support c))

theorem remaining_iff : CollatzResidualBase0SisterPhases.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rk el free
    exact old i rk el (fun h => free (Or.inl h))
  · intro rest i rk el free
    by_cases h : Added i
    · obtain ⟨x,hx,rfl⟩ := h
      exact full_transfer (outside rest) hx
    · exact rest i rk el (fun c => c.elim free h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0SisterPhases.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0OrdersComplete
