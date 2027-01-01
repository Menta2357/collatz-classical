import J22Rest28W354E199
namespace J22Rest28W354UnionAdaptive
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def Guard (z : Nat) : Prop := J22Rest28W354Union222.Guard z ∨ J22Rest28W354E199.Guard z
def Proposed (i : Nat) : Prop := ∃ z, Guard z ∧ i=a (354+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨z,h,rfl⟩ _ _ ih
  rcases h with ((h|h)|h)|h
  · exact J22Rest28W354Mask.solve z h ih
  · exact J22Rest28W354Collapse103.solve z h ih
  · exact J22Rest28W354CollapseTwo.solve z h ih
  · exact J22Rest28W354E199.solve z h ih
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
theorem disjoint (z : Nat) : ¬(J22Rest28W354Union222.Guard z ∧ J22Rest28W354E199.Guard z) := by
  rintro ⟨h,hc⟩
  have he := hc.1
  rcases h with (h|h)|h
  · have all : (List.range 128).all (fun r => decide (r%16≠12) || !J22Rest28W354Mask.check r) = true := by decide +kernel
    have mem : z%128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have ok := List.all_eq_true.mp all (z%128) mem
    have hr : (z%128)%16=12 := by rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 128)]; exact he
    unfold J22Rest28W354Mask.Guard at h
    simp [hr,h] at ok
  · have hg := h.1
    omega
  · rcases h with h|h <;> omega
end J22Rest28W354UnionAdaptive
