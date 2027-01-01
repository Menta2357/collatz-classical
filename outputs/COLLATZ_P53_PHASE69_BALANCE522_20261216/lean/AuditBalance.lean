import P53Bridge73
namespace P53Balance
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem live73 {i : Nat} (res : i%2048=73) (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at res <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega : ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49


theorem fresh (t : Nat) : Live (origin (27*t)) := by
  rw [show origin (27*t)=73+28311552*t by unfold origin; omega]
  exact live73 (by omega) (P53Three.affineSafe 73 28311552 t
    (by unfold P53Three.AffineSafe; decide))

theorem oldGraphGap {i : Nat} (res : i%2048=73) (j : Nat) :
    ¬ AutoRank.Edge P53Local521.rows j i := by
  have chk : P53Local521.rows.all (fun r =>
      decide (r.a%Nat.gcd r.d 2048 ≠ 73%Nat.gcd r.d 2048)) = true := by decide +kernel
  rintro ⟨r,mem,t,_,rfl⟩
  have neq := List.all_eq_true.mp chk r mem
  simp only [decide_eq_true_eq] at neq
  exact Four.affineAvoid neq res

end P53Balance
#check CollatzResidualBase0Rank0P53Phase55_57_69.convergence_iff_remaining
#print P53Balance.Link
#print P53Balance.Chain
#print P53Balance.Menu
#print P53Balance.Route
#print P53Balance.Restricted
#print P53Balance.Live
#print P53Balance.Priced
#print P53Balance.Span
#check P53Balance.plus
#print axioms P53Balance.plus
#check P53Balance.loop
#print axioms P53Balance.loop
#check P53Balance.same
#print axioms P53Balance.same
#check P53Balance.unique
#print axioms P53Balance.unique
#check P53Balance.backward
#print axioms P53Balance.backward
#check P53Balance.forward
#print axioms P53Balance.forward
#check P53Balance.v2
#print axioms P53Balance.v2
#check P53Balance.v3
#print axioms P53Balance.v3
#check P53Balance.vp2
#print axioms P53Balance.vp2
#check P53Balance.vp3
#print axioms P53Balance.vp3
#check P53Balance.shift
#print axioms P53Balance.shift
#check P53Balance.fromBooks
#print axioms P53Balance.fromBooks
#check P53Balance.invariant
#print axioms P53Balance.invariant
#check P53Balance.gap
#print axioms P53Balance.gap
#check P53Balance.sumChain
#print axioms P53Balance.sumChain
#check P53Balance.additiveRule
#print axioms P53Balance.additiveRule
#check P53Balance.nonnegChain
#print axioms P53Balance.nonnegChain
#check P53Balance.compose
#print axioms P53Balance.compose
#check P53Balance.pending73
#print axioms P53Balance.pending73
#check P53Balance.x73
#print axioms P53Balance.x73
#check P53Balance.y73
#print axioms P53Balance.y73
#check P53Balance.point73
#print axioms P53Balance.point73
#check P53Balance.neg73
#print axioms P53Balance.neg73
#check P53Balance.charge73
#print axioms P53Balance.charge73
#check P53Balance.negativeExcludes
#print axioms P53Balance.negativeExcludes
#check P53Balance.certify
#print axioms P53Balance.certify
#check P53Balance.smallOdd
#print axioms P53Balance.smallOdd
#check P53Balance.weightFloor
#print axioms P53Balance.weightFloor
#check P53Balance.exactPrice73
#print axioms P53Balance.exactPrice73
#check P53Balance.ceiling73
#print axioms P53Balance.ceiling73
#check P53Balance.obstruction73
#print axioms P53Balance.obstruction73
#check P53Balance.noCoverage521
#print axioms P53Balance.noCoverage521
#check P53Balance.goodBase
#print axioms P53Balance.goodBase
#check P53Balance.needsNegativeBase
#print axioms P53Balance.needsNegativeBase
#check P53Balance.noPureAffineDescent
#print axioms P53Balance.noPureAffineDescent
#check P53Balance.pending91
#print axioms P53Balance.pending91
#check P53Balance.x91
#print axioms P53Balance.x91
#check P53Balance.y91
#print axioms P53Balance.y91
#check P53Balance.liftChain
#print axioms P53Balance.liftChain
#check P53Balance.reachSpan
#print axioms P53Balance.reachSpan
#check P53Balance.bothUnits
#print axioms P53Balance.bothUnits
#check P53Balance.generate
#print axioms P53Balance.generate
#check P53Balance.terminalTest
#print axioms P53Balance.terminalTest
#check P53Balance.calibrated
#print axioms P53Balance.calibrated
#check P53Balance.size522
#print axioms P53Balance.size522
#check P53Balance.verified522
#print axioms P53Balance.verified522
#check P53Balance.wf522
#print axioms P53Balance.wf522
#check P53Balance.noCycle522
#print axioms P53Balance.noCycle522
#check P53Balance.scaleFloor
#print axioms P53Balance.scaleFloor
#check P53Balance.switchDown
#print axioms P53Balance.switchDown
#check P53Balance.leftA
#print axioms P53Balance.leftA
#check P53Balance.leftB
#print axioms P53Balance.leftB
#check P53Balance.rightA
#print axioms P53Balance.rightA
#check P53Balance.rightB
#print axioms P53Balance.rightB
#check P53Balance.switch
#print axioms P53Balance.switch
#check P53Balance.pricedExample
#print axioms P53Balance.pricedExample
#check P53Balance.leaf73
#print axioms P53Balance.leaf73
#check P53Balance.bridge73
#print axioms P53Balance.bridge73
#check P53Balance.bridgeExterior
#print axioms P53Balance.bridgeExterior
#check P53Balance.live73
#print axioms P53Balance.live73
#check P53Balance.fresh
#print axioms P53Balance.fresh
#check P53Balance.oldGraphGap
#print axioms P53Balance.oldGraphGap
