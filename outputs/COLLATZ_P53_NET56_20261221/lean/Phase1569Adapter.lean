import CollatzResidualBase0Rank0P53Phase51Total

namespace Phase1569Adapter
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)

/-- The exterior after both phase 51 and phase 1569 are removed. -/
def Rest1569 : Prop :=
  ∀ i : Nat, Live i → ¬Added135 i →
    i%2048≠51 → i%2048≠1569 → Transfer i

def Selector : Prop :=
  ∀ i : Nat, Live i → ¬Added135 i → i%2048≠51 →
    i%2048=1569 → Transfer i

theorem restrict (rest : Phase51Adapter.Rest51) : Rest1569 :=
  fun i hl ha h51 _ => rest i hl ha h51

theorem restore (rest : Rest1569) (sel : Selector) : Phase51Adapter.Rest51 := by
  intro i hl ha h51
  by_cases h1569 : i%2048=1569
  · exact sel i hl ha h51 h1569
  · exact rest i hl ha h51 h1569

theorem rest51_iff_rest1569 (sel : Rest1569 → Selector) :
    Phase51Adapter.Rest51 ↔ Rest1569 :=
  ⟨restrict,fun rest => restore rest (sel rest)⟩

theorem remaining_iff_rest1569 (sel : Rest1569 → Selector) :
    CollatzResidualBase0Rank0P53Phase51Total.Remaining0 ↔ Rest1569 :=
  rest51_iff_rest1569 sel

theorem convergence_iff_rest1569 (sel : Rest1569 → Selector) :
    (∀ n : Nat, 0<n → Converges n) ↔ Rest1569 :=
  CollatzResidualBase0Rank0P53Phase51Total.convergence_iff_remaining.trans
    (remaining_iff_rest1569 sel)

/-- The new source contract forbids both removed phases. -/
def Source (i : Nat) : Prop :=
  Phase51Adapter.Source i ∧ i%2048≠1569

theorem pay (rest : Rest1569) {i : Nat} (src : Source i) : Transfer i := by
  obtain ⟨hs,h1569⟩ := src
  rcases hs with hd | hf | ⟨safe,old,current,h1137,h51⟩
  · exact Base0Direct27.transfer i hd
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
  · by_cases hd : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i hd
    by_cases hf : CollatzResidualBase0Rank0A11Favorable.Removed i
    · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
    exact rest i (Phase51Adapter.liveOfSafe safe hd hf old current)
      (fun h => h1137 (Dual51.addedPhase h)) h51 h1569

end Phase1569Adapter
