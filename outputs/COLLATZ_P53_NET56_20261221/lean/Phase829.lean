import CollatzResidualBase0Rank0P53MultiPhase523

namespace Phase829
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)

/-- The complete common exterior, including all earlier removals and phase 829. -/
def Removed (i : Nat) : Prop := MultiPhase523.Block i ∨ i%2048=829

def Rest829 : Prop := MultiPhase523.Rest Removed

def Source (i : Nat) : Prop := MultiPhase523.Source i ∧ i%2048≠829

/-- A source is paid only by the common exterior or an independent terminal. -/
theorem pay (rest : Rest829) {i : Nat} (src : Source i) : Transfer i := by
  obtain ⟨⟨⟨hs,h1569⟩,hblock⟩,h829⟩ := src
  rcases hs with hd | hf | ⟨safe,old,current,h1137,h51⟩
  · exact Base0Direct27.transfer i hd
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
  · by_cases hd : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i hd
    by_cases hf : CollatzResidualBase0Rank0A11Favorable.Removed i
    · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
    exact rest i (Phase51Adapter.liveOfSafe safe hd hf old current)
      (fun h => h1137 (Dual51.addedPhase h)) h51 h1569
      (by intro hr; rcases hr with hb | he; exact hblock hb; exact h829 he)

/-- The integrated previous residual and the new common exterior. -/
theorem restrict (old : CollatzResidualBase0Rank0P53MultiPhase523.Remaining0) :
    Rest829 := by
  intro i hl ha h51 h1569 hr
  exact old i hl ha h51 h1569 (by intro hb; exact hr (Or.inl hb))

theorem restore (rest : Rest829)
    (pay829 : ∀ i : Nat, Live i → ¬Added135 i →
       i%2048≠51 → i%2048≠1569 → i%2048=829 → Transfer i) :
    CollatzResidualBase0Rank0P53MultiPhase523.Remaining0 := by
  intro i hl ha h51 h1569 hb
  by_cases h829 : i%2048=829
  · exact pay829 i hl ha h51 h1569 h829
  · exact rest i hl ha h51 h1569 (by
      intro hr
      rcases hr with hblock | he
      · exact hb hblock
      · exact h829 he)

end Phase829
