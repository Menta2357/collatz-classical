import Joint73_1107_85

namespace CollatzResidualBase0Rank0P53Joint73_1107_85
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := Joint73_1107_85.Exterior

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Remaining0 :=
  Joint73_1107_85.remaining_iff

theorem restore (h : Remaining0) : CollatzResidualBase0Rank0P53Phase829.Remaining0 :=
  Joint73_1107_85.restoreAllFormerCalls h

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  Joint73_1107_85.collatz_iff_exterior

def NewlyRemoved (i : Nat) : Prop :=
  i % 2048 = 73 ∨ Phase1107GuardedCandidate.Cut i ∨ Joint73_1107_85.Cut85 i

def WasPending (i : Nat) : Prop :=
  P53Balance.Live i ∧ ¬R107Adaptive.Added135 i ∧ i % 2048 ≠ 51 ∧
  i % 2048 ≠ 1569 ∧ ¬Phase829.Removed i

theorem exact_active_scope :
    Remaining0 ↔ ∀ i : Nat, WasPending i → ¬NewlyRemoved i → Transfer i := by
  constructor
  · intro h i hi hn
    obtain ⟨hl,ha,h51,h1569,h829⟩ := hi
    exact h i hl ha h51 h1569 h829
      (fun p => hn (Or.inl p)) (fun p => hn (Or.inr (Or.inl p)))
      (fun p => hn (Or.inr (Or.inr p)))
  · intro h i hl ha h51 h1569 h829 h73 h1107 h85
    exact h i ⟨hl,ha,h51,h1569,h829⟩
      (fun p => p.elim h73 (fun q => q.elim h1107 h85))

theorem count85 : Joint73_1107_85.rows.length = 172 := Joint73_1107_85.count

theorem removed85_was_pending {i : Nat} (h : Joint73_1107_85.Cut85 i) :
    WasPending i := by
  exact Joint73_1107_85.cut85_is_active h

theorem removed85_proven {i : Nat} (h : Joint73_1107_85.Cut85 i) : Transfer i :=
  Joint73_1107_85.direct h

#print axioms remaining_iff
#print axioms restore
#print axioms convergence_iff_remaining
#print axioms exact_active_scope
#print axioms count85
#print axioms removed85_was_pending
#print axioms removed85_proven
end CollatzResidualBase0Rank0P53Joint73_1107_85
