import J22Rest28W354Union91397
import J22Rest28W354E199Q3
namespace J22Rest28W354Union91429
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def Guard (z : Nat) : Prop := J22Rest28W354Union91397.Guard z ∨ J22Rest28W354E199Q3.Guard z
def Proposed (i : Nat) : Prop := ∃ z, Guard z ∧ i=a (354+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨z,h,rfl⟩ hl hn ih
  rcases h with h|h
  · exact J22Rest28W354Union91397.solves _ ⟨z,h,rfl⟩ hl hn ih
  · exact J22Rest28W354E199Q3.solve z h ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  rintro ⟨z,h,rfl⟩
  have e : JointGate92V7Last22Guard.edge22 (188+1024*(354+512*z)) = a (354+512*z) := by
    unfold JointGate92V7Last22Guard.edge22 a
    omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(354+512*z))
  rw [e] at live
  exact ⟨live.1,live.2,.inr ⟨z,h,rfl⟩⟩
theorem disjoint (z : Nat) : ¬(J22Rest28W354Union91397.Guard z ∧ J22Rest28W354E199Q3.Guard z) := by
  rintro ⟨h,hq⟩
  rcases h with h|h
  · have hn : J22Rest28W354E199Rat18.Guard z := by
      rcases h with old|new
      · exact J22Rest28W354Union30443.old_included z ((J22Rest28W354Union91397.overlapSector z hq.1).1 old)
      · exact new
    exact J22Rest28W354E199Q3.disjoint (z/16) ⟨hq.2,hn.2⟩
  · exact J22Rest28W354E199Q3.disjointReturns (z/16) ⟨hq.2,h.2⟩
end J22Rest28W354Union91429
