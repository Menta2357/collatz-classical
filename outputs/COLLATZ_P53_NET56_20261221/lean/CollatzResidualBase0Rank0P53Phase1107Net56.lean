import Phase1107AfterTriple
namespace CollatzResidualBase0Rank0P53Phase1107Net56
open CollatzCharacterBridge.CoberturaInverted
def Remaining0 : Prop := Phase1107AdaptiveNet.Exterior

theorem remaining_iff : CollatzResidualBase0Rank0P53Joint73_1107_85.Remaining0 ↔ Remaining0 :=
  Phase1107AfterTriple.candidate_iff

theorem restore (h : Remaining0) : CollatzResidualBase0Rank0P53Joint73_1107_85.Remaining0 :=
  remaining_iff.mpr h

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Joint73_1107_85.convergence_iff_remaining.trans remaining_iff

theorem exact_active_scope :
    Remaining0 ↔ ∀ i : Nat, CollatzResidualBase0Rank0P53Joint73_1107_85.WasPending i →
    ¬CollatzResidualBase0Rank0P53Joint73_1107_85.NewlyRemoved i →
    ¬Phase1107AdaptiveNet.Cut i → Transfer i := by
  constructor
  · intro h i hi hn hh
    obtain ⟨hl,ha,h51,h1569,h829⟩ := hi
    exact h i hl ha h51 h1569 h829
      (fun p => hn (Or.inl p)) (fun p => hn (Or.inr (Or.inl p)))
      (fun p => hn (Or.inr (Or.inr p))) hh
  · intro h i hl ha h51 h1569 h829 h73 h1107 h85 hh
    exact h i ⟨hl,ha,h51,h1569,h829⟩
      (fun p => p.elim h73 (fun q => q.elim h1107 h85)) hh

theorem strictly_new {i : Nat} (h : Phase1107AdaptiveNet.Cut i) :
    CollatzResidualBase0Rank0P53Joint73_1107_85.WasPending i ∧
    ¬CollatzResidualBase0Rank0P53Joint73_1107_85.NewlyRemoved i :=
  Phase1107AfterTriple.strictly_new h
theorem count56 : (Phase1107AdaptiveDirect.rows.map (fun r =>
  ((List.range 9).filter (fun t => decide (Phase1107AdaptiveNet.val r t %54 ≠ 9))).length)).sum = 56 :=
  Phase1107AfterTriple.count56

#print axioms remaining_iff
#print axioms restore
#print axioms convergence_iff_remaining
#print axioms exact_active_scope
#print axioms strictly_new
#print axioms count56
end CollatzResidualBase0Rank0P53Phase1107Net56
