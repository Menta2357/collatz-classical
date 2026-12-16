import CollatzResidualBase0Rank0P53Phase39_677

namespace P53Local29
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Only the 32 remaining experimental entries of Phase13.switches.
    Entry 14 (zero based) was already absent in the audited 677 graph. -/
def trials := Phase13.switches.take 14 ++ Phase13.switches.drop 15
def front := P53Repair677.rows.take 213
def back := P53Repair677.rows.drop 245
def clean := front ++ back
def rank330 := P53Repair677.rank

theorem decomposition : P53Repair677.rows = front ++ (trials ++ back) := by rfl
theorem counts : trials.length = 32 ∧ clean.length = 330 := by exact ⟨rfl,rfl⟩
theorem preserve13 : back = Phase13.uniformRows ++ back.drop 4 := by rfl

theorem checked330 : clean.all (AutoRank.check P53Repair677.weights) = true := by
  have old := P53Repair677.checked
  rw [decomposition] at old
  simp only [List.all_append,Bool.and_eq_true] at old
  rw [clean,List.all_append,old.1,old.2.2]
  rfl

theorem contraction330 {i j : Nat} (e : AutoRank.Edge clean j i) :
    4096 * rank330 j < 729 * rank330 i := AutoRank.contraction checked330 e

theorem wf330 : WellFounded (AutoRank.Edge clean) := AutoRank.wellFounded checked330

theorem noCycle330 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge clean) i i :=
  AutoRank.noCycle checked330 i

/-- Re-exhibit the physical chain of 13 with no hypothesis for any trial. -/
theorem fourOnly (t : Nat)
    (ih : ∀ j, AutoRank.Edge clean j (13+2048*t) →
      4096 * rank330 j < 729 * rank330 (13+2048*t) → Transfer j) :
    Transfer (13+2048*t) := by
  have pay (b d : Nat) (m : (⟨13,2048,b,d⟩ : Four.Row) ∈ Phase13.uniformRows) :
      Transfer (b+d*t) := by
    have e : AutoRank.Edge clean (b+d*t) (13+2048*t) := by
      refine ⟨⟨13,2048,b,d⟩,List.mem_append_right _ ?_,t,rfl,rfl⟩
      rw [preserve13]
      exact List.mem_append_left _ m
    exact ih _ e (contraction330 e)
  intro x
  have x1 := (P53Three.meeting (Phase13.p00 t) (Phase13.p01 t)).mp x
  have y1 := pay 1345 196608 (List.mem_of_getElem? (i:=0) rfl) x1
  have x2 := (P53Three.meeting (Phase13.p02 t) (Phase13.p03 t)).mp y1
  have y2 := pay 24223 3538944 (List.mem_of_getElem? (i:=1) rfl) x2
  have x3 := (P53Three.meeting (Phase13.p04 t) (Phase13.p05 t)).mp y2
  have y3 := pay 2269 331776 (List.mem_of_getElem? (i:=2) rfl) x3
  have x4 := (P53Three.meeting (Phase13.p06 t) (Phase13.p07 t)).mp y3
  have y4 := pay 93 13824 (List.mem_of_getElem? (i:=3) rfl) x4
  exact (P53Three.meeting (Phase13.p08 t) (Phase13.p09 t)).mp y4

theorem incoming1 (t : Nat) :
    AutoRank.Edge clean (3727389+10871635968*t) (1+6144*t) :=
  ⟨⟨1,6144,3727389,10871635968⟩,List.mem_of_getElem? (i:=260) rfl,t,rfl,rfl⟩

/-- Already at parameter zero the real edge from phase 1 caps the weight at 1. -/
theorem frozenLimit (w : Nat)
    (h : 4096 * (w * (2*3727389+1)) < 729 * rank330 1) : w ≤ 1 := by
  rw [show rank330 1=13961946*3 by decide] at h
  omega

end P53Local29
