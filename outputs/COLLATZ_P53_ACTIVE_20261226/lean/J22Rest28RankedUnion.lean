import J22Rest28RankedExtras
import J22Rest28CRT85

namespace J22Rest28RankedUnion
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def extra (r : Nat) : Bool := [125,258,363,370,468].contains r
def guard (w : Nat) : Prop :=
  J22Rest28RankedCore.Guard w ∨ extra (w%512)=true
def Proposed (i : Nat) : Prop :=
  J22Rest28RankedCore.Proposed i ∨ J22Rest28W370.Proposed i ∨
    J22Rest28Crossings.Proposed i ∨ J22Rest28W468.Proposed i ∨
    J22Rest28W258.Proposed i
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i (h|h|h|h|h)
  · exact J22Rest28RankedCore.solves i h
  · exact J22Rest28RankedExtras.solves370 i h
  · exact J22Rest28RankedExtras.solvesCrossings i h
  · exact J22Rest28RankedExtras.solves468 i h
  · exact J22Rest28W258.solves i h

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  intro hp
  have ho : LiveNow i ∧ ¬Joint1001.Candidate i := by
    rcases hp with h|h|h|h|h
    · exact ⟨((J22Rest28CRT85.exact_delta i).mpr h).1, ((J22Rest28CRT85.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28W370.exact_delta i).mpr h).1, ((J22Rest28W370.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28Crossings.exact_delta i).mpr h).1, ((J22Rest28Crossings.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28W468.exact_delta i).mpr h).1, ((J22Rest28W468.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28W258.exact_delta i).mpr h).1, ((J22Rest28W258.exact_delta i).mpr h).2.1⟩
  exact ⟨ho.1,ho.2,Or.inr hp⟩

private theorem residue (r z : Nat) (hr : r<512) : (r+512*z)%512=r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem normalized (i : Nat) : Proposed i ↔ ∃ w, guard w ∧ i=a w := by
  constructor
  · rintro (⟨w,h,rfl⟩|⟨z,rfl⟩|⟨w,z,hw,rfl⟩|⟨w,z,rfl,rfl⟩|⟨w,z,rfl,rfl⟩)
    · exact ⟨w,Or.inl h,rfl⟩
    · refine ⟨370+512*z,Or.inr ?_,rfl⟩
      rw [residue _ _ (by decide)]
      decide
    · rcases hw with rfl|rfl
      · refine ⟨125+512*z,Or.inr ?_,rfl⟩
        rw [residue _ _ (by decide)]
        decide
      · refine ⟨363+512*z,Or.inr ?_,rfl⟩
        rw [residue _ _ (by decide)]
        decide
    · refine ⟨468+512*z,Or.inr ?_,rfl⟩
      rw [residue _ _ (by decide)]
      decide
    · refine ⟨258+512*z,Or.inr ?_,rfl⟩
      rw [residue _ _ (by decide)]
      decide
  rintro ⟨w,hw,rfl⟩
  rcases hw with hc|he
  · exact Or.inl ⟨w,hc,rfl⟩
  have eq : w=w%512+512*(w/512) := by omega
  have choices : w%512=125 ∨ w%512=258 ∨ w%512=363 ∨ w%512=370 ∨ w%512=468 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      (List.contains_iff_mem.mp he)
  rw [eq]
  rcases choices with h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inl ⟨125,w/512,Or.inl rfl,by rw [h]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨258,w/512,rfl,by rw [h]⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨363,w/512,Or.inr rfl,by rw [h]⟩))
  · exact Or.inr (Or.inl ⟨w/512,by rw [h]; rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨468,w/512,rfl,by rw [h]⟩)))

theorem indexed_injective {w v : Nat} (h : a w=a v) : w=v := by
  unfold a at h
  omega

theorem extra_disjoint (r : Nat) (h : extra r=true) :
    J22Rest28RankedCore.checks r=false := by
  have hs : r=125 ∨ r=258 ∨ r=363 ∨ r=370 ∨ r=468 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      (List.contains_iff_mem.mp h)
  rcases hs with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end J22Rest28RankedUnion
