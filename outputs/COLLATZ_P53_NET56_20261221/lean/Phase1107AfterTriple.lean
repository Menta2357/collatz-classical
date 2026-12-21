import Phase1107AdaptiveNet
import CollatzResidualBase0Rank0P53Joint73_1107_85

namespace Phase1107AfterTriple
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0P53Joint73_1107_85
set_option maxHeartbeats 15000000

private theorem residueFacts : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%2048=1107 ∧ r.d%2048=0 ∧ r.d%134217728=0 ∧
      r.a%134217728≠11239179347%134217728)) = true := by decide +kernel

theorem on1107 {i : Nat} (h : Phase1107AdaptiveNet.Cut i) : i%2048=1107 := by
  obtain ⟨r,hr,t,rfl,_⟩ := h
  obtain ⟨ha,hd,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp residueFacts r hr)
  unfold Phase1107AdaptiveNet.val
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

theorem disjoint1107 {i : Nat} (h : Phase1107AdaptiveNet.Cut i) :
    ¬ Phase1107GuardedCandidate.Cut i := by
  obtain ⟨r,hr,t,rfl,_⟩ := h
  obtain ⟨_,_,hd,ha⟩ := of_decide_eq_true (List.all_eq_true.mp residueFacts r hr)
  have he : (r.a+r.d*t)%134217728=r.a%134217728 := by
    rw [Nat.add_mod,Nat.mul_mod,hd]
    simp
  rintro ⟨z,hz,_⟩
  unfold Phase1107AdaptiveNet.val Phase1107GuardedCandidate.a at hz
  have hh : (11239179347+17179869184*z)%134217728 = 11239179347%134217728 := by omega
  rw [hz,hh] at he
  exact ha he.symm

private theorem residue85 : Joint73_1107_85.rows.all (fun r =>
    decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel

private theorem on85 {i : Nat} (h : Joint73_1107_85.Cut85 i) : i%2048=85 := by
  obtain ⟨r,hr,t,rfl⟩ := h
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp residue85 r hr)
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

theorem strictly_new {i : Nat} (h : Phase1107AdaptiveNet.Cut i) :
    WasPending i ∧ ¬NewlyRemoved i := by
  have hp := on1107 h
  exact ⟨Phase1107AdaptiveNet.cut_active h,
    fun z => z.elim (fun v => by omega) (fun v => v.elim (disjoint1107 h)
      (fun f => by have hm := on85 f; omega))⟩

theorem candidate_iff :
    Remaining0 ↔ Phase1107AdaptiveNet.Exterior :=
  CollatzResidualBase0Rank0P53Joint73_1107_85.remaining_iff.symm.trans Phase1107AdaptiveNet.remaining_iff

theorem count56 : (Phase1107AdaptiveDirect.rows.map (fun r =>
  ((List.range 9).filter (fun t => decide (Phase1107AdaptiveNet.val r t %54 ≠ 9))).length)).sum = 56 :=
  Phase1107AdaptiveNet.count
#print axioms strictly_new
#print axioms candidate_iff
#print axioms count56
end Phase1107AfterTriple
