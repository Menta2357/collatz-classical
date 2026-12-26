import J22Rest28W354Book46T22
namespace J22Rest28W354Union7450
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def Guard (z : Nat) : Prop := J22Rest28W354Union7449.Guard z ∨ J22Rest28W354Book46T22.Guard z
def Proposed (i : Nat) : Prop := ∃ z, Guard z ∧ i=a (354+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨z,h,rfl⟩ _ _ ih
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h
  · exact J22Rest28W354Mask.solve z h ih
  · exact J22Rest28W354Collapse103.solve z h ih
  · exact J22Rest28W354CollapseTwo.solve z h ih
  · exact J22Rest28W354E199.solve z h ih
  · exact J22Rest28W354Book119.solve z h ih
  · exact J22Rest28W354Book105.solve z h ih
  · exact J22Rest28W354Book46Mask.solve z h ih
  · exact J22Rest28W354Book46T22.solve z h ih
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
theorem disjoint (z : Nat) : ¬(J22Rest28W354Union7449.Guard z ∧ J22Rest28W354Book46T22.Guard z) := by
  rintro ⟨h,hc⟩
  have hc1 := hc.1
  have hc2 := hc.2
  rcases h with (((((h|h)|h)|h)|h)|h)|h
  · unfold J22Rest28W354Mask.Guard at h
    rw [hc1] at h
    exact (by decide +kernel : ¬J22Rest28W354Mask.check 46=true) h
  · have hg := h.1
    omega
  · rcases h with h|h <;> omega
  · have hg := h.1
    omega
  · unfold J22Rest28W354Book119.Guard at h
    omega
  · unfold J22Rest28W354Book105.Guard at h
    omega
  · have hh := h.2
    rw [hc2] at hh
    exact (by decide +kernel : ¬J22Rest28W354Book46Mask.check 22=true) hh
end J22Rest28W354Union7450
