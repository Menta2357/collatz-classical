import J22Rest28RankedUnion488
import J22Rest28W173FullGeneral
namespace J22Rest28RankedUnion489
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def guard (w : Nat) : Prop := J22Rest28RankedUnion488.guard w ∨ w%512=173
def Proposed (i : Nat) : Prop := J22Rest28RankedUnion488.Proposed i ∨ J22Rest28W173FullGeneral.Proposed i
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  intro i hi
  rcases hi with h|h
  · exact J22Rest28RankedUnion488.solves i h
  · exact J22Rest28W173FullGeneral.solves i h
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  intro h
  have ho : LiveNow i ∧ ¬Joint1001.Candidate i := by
    rcases h with p|p
    · exact ⟨((J22Rest28RankedUnion488.exact_delta i).mpr p).1, ((J22Rest28RankedUnion488.exact_delta i).mpr p).2.1⟩
    · exact ⟨((J22Rest28W173FullGeneral.exact_delta i).mpr p).1, ((J22Rest28W173FullGeneral.exact_delta i).mpr p).2.1⟩
  exact ⟨ho.1,ho.2,Or.inr h⟩
theorem normalized (i : Nat) : Proposed i ↔ ∃ w, guard w ∧ i=a w := by
  constructor
  · rintro (h|⟨t,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := (J22Rest28RankedUnion488.normalized i).mp h
      exact ⟨w,Or.inl hw,rfl⟩
    · exact ⟨173+512*t,Or.inr (by omega),rfl⟩
  rintro ⟨w,hw,rfl⟩
  rcases hw with h|h
  · exact Or.inl ((J22Rest28RankedUnion488.normalized _).mpr ⟨w,h,rfl⟩)
  · refine Or.inr ⟨w/512,?_⟩
    have e : w=173+512*(w/512) := by omega
    rw [←e]
theorem extra_disjoint (w : Nat) (hw : w%512=173) : ¬J22Rest28RankedUnion488.guard w := by
  unfold J22Rest28RankedUnion488.guard J22Rest28RankedUnion487.guard J22Rest28RankedUnion486.guard J22Rest28RankedUnion486.extra J22Rest28RankedUnion482.guard J22Rest28RankedUnion.guard J22Rest28RankedCore.Guard J22Rest28BookCatalogThree.NewSet
  rw [hw]
  decide +kernel
theorem disjoint (i : Nat) : ¬(J22Rest28RankedUnion488.Proposed i ∧ J22Rest28W173FullGeneral.Proposed i) := by
  rintro ⟨h,⟨t,e⟩⟩
  obtain ⟨w,hw,hi⟩ := (J22Rest28RankedUnion488.normalized i).mp h
  have he : w=173+512*t := J22Rest28RankedUnion.indexed_injective (hi.symm.trans e)
  exact extra_disjoint w (by omega) hw
end J22Rest28RankedUnion489
