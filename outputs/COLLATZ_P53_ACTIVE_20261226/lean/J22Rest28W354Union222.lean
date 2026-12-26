import J22Rest28W354CollapseTwo
namespace J22Rest28W354Union222
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def Guard (z : Nat) : Prop := J22Rest28W354Union220.Guard z ∨ J22Rest28W354CollapseTwo.Guard z
def Proposed (i : Nat) : Prop := ∃ z, Guard z ∧ i=a (354+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨z,h,rfl⟩ _ _ ih
  rcases h with (h|h)|h
  · exact J22Rest28W354Mask.solve z h ih
  · exact J22Rest28W354Collapse103.solve z h ih
  · exact J22Rest28W354CollapseTwo.solve z h ih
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
theorem disjoint (z : Nat) : ¬(J22Rest28W354Union220.Guard z ∧ J22Rest28W354CollapseTwo.Guard z) := by
  rintro ⟨h,hc⟩
  have hz : z%128=(z%256)%128 := (Nat.mod_mod_of_dvd z (by decide : 128 ∣ 256)).symm
  rcases h with h|h
  · unfold J22Rest28W354Mask.Guard at h
    rw [hz] at h
    rcases hc with e|e <;> rw [e] at h <;> exact (by decide +kernel : ¬ J22Rest28W354Mask.check (26%128)=true) h
  · unfold J22Rest28W354Collapse103.Guard at h
    rcases hc with e|e
    · rw [e] at h
      exact (by decide +kernel : ¬ J22Rest28W354Collapse103.check 26=true) h.2
    · rw [e] at h
      exact (by decide +kernel : ¬ J22Rest28W354Collapse103.check 154=true) h.2
end J22Rest28W354Union222
