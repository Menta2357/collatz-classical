import J22Rest28W354E199QReturn
namespace J22Rest28W354Union91397
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def Guard (z : Nat) : Prop := J22Rest28W354Union30443.Guard z ∨ J22Rest28W354E199QReturn.Guard z
def Proposed (i : Nat) : Prop := ∃ z, Guard z ∧ i=a (354+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨z,h,rfl⟩ hl hn ih
  rcases h with h|h
  · exact J22Rest28W354Union30443.solves _ ⟨z,h,rfl⟩ hl hn ih
  · exact J22Rest28W354E199QReturn.solve z h ih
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
theorem overlapSector (z : Nat) (hc : z%16=12) :
    J22Rest28W354Union30059.Guard z ↔ J22Rest28W354E199.Guard z := by
  constructor
  · intro h
    rcases h with (hp|h59|h44)|hLast
    · rcases hp with ((((((h|h)|h)|hE)|h)|h)|h)|h
      · have all : (List.range 128).all (fun r => decide (r%16≠12) || !J22Rest28W354Mask.check r) = true := by decide +kernel
        have mem : z%128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
        have ok := List.all_eq_true.mp all (z%128) mem
        have hr : (z%128)%16=12 := by rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 128)]; exact hc
        unfold J22Rest28W354Mask.Guard at h
        simp [hr,h] at ok
      · have hg := h.1
        omega
      · rcases h with h|h <;> omega
      · exact hE
      · unfold J22Rest28W354Book119.Guard at h
        omega
      · unfold J22Rest28W354Book105.Guard at h
        omega
      · have hh := h.1
        omega
      · have hh := h.1
        omega
    · have hh := h59.1
      omega
    · have hh := h44.1
      omega
    · have hh := hLast.1
      omega
  · intro h
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
theorem disjoint (z : Nat) : ¬(J22Rest28W354Union30443.Guard z ∧ J22Rest28W354E199QReturn.Guard z) := by
  rintro ⟨h,hq⟩
  have hn : J22Rest28W354E199Rat18.Guard z := by
    rcases h with old|new
    · exact J22Rest28W354Union30443.old_included z ((overlapSector z hq.1).1 old)
    · exact new
  exact J22Rest28W354E199QReturn.disjoint (z/16) ⟨hq.2,hn.2⟩
end J22Rest28W354Union91397
