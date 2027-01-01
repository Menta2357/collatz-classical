import Phase1107Outside73
import Phase1107GuardedCandidate
import Phase73Cotejo
namespace Joint73_1107
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live NewDown newRank)
open Phase1107GuardedCandidate (Cut Guard)
def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Cut j → Transfer j

theorem restoreOutside73 (h : Exterior) : Phase73Extreme.Exterior := by
  suffices go : ∀ n : Nat, ∀ j : Nat, newRank j = n →
      Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
      ¬Phase829.Removed j → j%2048≠73 → Transfer j by
    intro j hj ha h51 h1569 hr h73
    exact go (newRank j) j rfl hj ha h51 h1569 hr h73
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j eq hj ha h51 h1569 hr h73
    by_cases hc : Cut j
    · obtain ⟨t, rfl, _⟩ := hc
      apply Phase1107Outside73.transfer t
      intro k hk hka hk51 hk1569 hkr price hk73
      unfold NewDown at price
      unfold Phase1107GuardedCandidate.a at eq
      exact ih (newRank k) (by omega) k rfl hk hka hk51 hk1569 hkr hk73
    · exact h j hj ha h51 h1569 hr h73 hc

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    exact Phase73Cotejo.equivalent.mpr (restoreOutside73 h)

theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff

theorem restoreHistorical73 (h : Exterior) (u : Nat) :
    Transfer (73+196608*u) :=
  Phase73Cotejo.historical_call_full_domain (restoreOutside73 h) u

theorem restoreAllFormerCalls (h : Exterior) :
    CollatzResidualBase0Rank0P53Phase829.Remaining0 := remaining_iff.mpr h

#print axioms remaining_iff
#print axioms restoreHistorical73
end Joint73_1107
