import CollatzResidualBase0Rank0P53Phase1569

namespace MultiPhase523
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)

/-- A simultaneous removal uses one exterior for every member of S. -/
def Rest (S : Nat → Prop) : Prop :=
  ∀ i : Nat, Live i → ¬Added135 i →
    i%2048≠51 → i%2048≠1569 → ¬S i → Transfer i

def Pays (S : Nat → Prop) : Prop :=
  ∀ i : Nat, Live i → ¬Added135 i →
    i%2048≠51 → i%2048≠1569 → S i → Transfer i

theorem restrict {S : Nat → Prop}
    (old : CollatzResidualBase0Rank0P53Phase1569.Remaining0) : Rest S :=
  fun i hl ha h51 h1569 _ => old i hl ha h51 h1569

theorem restore {S : Nat → Prop} (rest : Rest S) (pay : Pays S) :
    CollatzResidualBase0Rank0P53Phase1569.Remaining0 := by
  intro i hl ha h51 h1569
  by_cases hs : S i
  · exact pay i hl ha h51 h1569 hs
  · exact rest i hl ha h51 h1569 hs

/-- The producer must use the SAME `Rest S` in every phase. -/
theorem simultaneous {S : Nat → Prop} (producer : Rest S → Pays S) :
    CollatzResidualBase0Rank0P53Phase1569.Remaining0 ↔ Rest S :=
  ⟨restrict,fun rest => restore rest (producer rest)⟩

theorem convergence_iff {S : Nat → Prop} (producer : Rest S → Pays S) :
    (∀ n : Nat, 0<n → Converges n) ↔ Rest S :=
  CollatzResidualBase0Rank0P53Phase1569.convergence_iff_remaining.trans
    (simultaneous producer)

def Block (i : Nat) : Prop :=
  i%2048=2041 ∨ i%2048=555 ∨ i%2048=1239 ∨ i%2048=405

def RestBlock : Prop := Rest Block

/-- Sources in the old exterior are paid only when they avoid the WHOLE block. -/
def Source (i : Nat) : Prop := Phase1569Adapter.Source i ∧ ¬Block i

theorem pay (rest : RestBlock) {i : Nat} (src : Source i) : Transfer i := by
  obtain ⟨⟨hs,h1569⟩,hblock⟩ := src
  rcases hs with hd | hf | ⟨safe,old,current,h1137,h51⟩
  · exact Base0Direct27.transfer i hd
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
  · by_cases hd : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i hd
    by_cases hf : CollatzResidualBase0Rank0A11Favorable.Removed i
    · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
    exact rest i (Phase51Adapter.liveOfSafe safe hd hf old current)
      (fun h => h1137 (Dual51.addedPhase h)) h51 h1569 hblock

end MultiPhase523
