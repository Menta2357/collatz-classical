import J22Rest28BookCatalogThree
namespace J22Rest28RankedUnion486
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def extra (r : Nat) : Prop := r=78 ∨ J22Rest28BookCatalogThree.NewSet r
def guard (w : Nat) : Prop := J22Rest28RankedUnion482.guard w ∨ extra (w%512)
def Proposed (i : Nat) : Prop :=
  J22Rest28RankedUnion482.Proposed i ∨ J22Rest28W78.Proposed i ∨ J22Rest28BookCatalogThree.Proposed i
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  intro i hi
  rcases hi with h|h|h
  · exact J22Rest28RankedUnion482.solves i h
  · exact J22Rest28W78.solves i h
  · exact J22Rest28BookCatalogThree.solves i h

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  intro hp
  have ho : LiveNow i ∧ ¬Joint1001.Candidate i := by
    rcases hp with h|h|h
    · exact ⟨((J22Rest28RankedUnion482.exact_delta i).mpr h).1, ((J22Rest28RankedUnion482.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28W78.exact_delta i).mpr h).1, ((J22Rest28W78.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28BookCatalogThree.exact_delta i).mpr h).1, ((J22Rest28BookCatalogThree.exact_delta i).mpr h).2.1⟩
  exact ⟨ho.1,ho.2,Or.inr hp⟩

private theorem residue (r z : Nat) (hr : r<512) : (r+512*z)%512=r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem normalized (i : Nat) : Proposed i ↔ ∃ w, guard w ∧ i=a w := by
  constructor
  · rintro (h|⟨t,rfl⟩|⟨w,t,hw,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := (J22Rest28RankedUnion482.normalized i).mp h
      exact ⟨w,Or.inl hw,rfl⟩
    · refine ⟨78+512*t,Or.inr (Or.inl ?_),rfl⟩
      exact residue _ _ (by decide)
    · have hlt : w<512 := by rcases hw with rfl|rfl|rfl <;> decide
      refine ⟨w+512*t,Or.inr (Or.inr ?_),rfl⟩
      rw [residue _ _ hlt]
      exact hw
  rintro ⟨w,hw,rfl⟩
  rcases hw with h|h|h
  · exact Or.inl ((J22Rest28RankedUnion482.normalized _).mpr ⟨w,h,rfl⟩)
  · refine Or.inr (Or.inl ⟨w/512,?_⟩)
    have e : w=78+512*(w/512) := by omega
    rw [←e]
  · refine Or.inr (Or.inr ⟨w%512,w/512,h,?_⟩)
    have e : w=w%512+512*(w/512) := by omega
    rw [←e]

theorem extra_disjoint (w : Nat) (h : extra (w%512)) : ¬J22Rest28RankedUnion482.guard w := by
  intro ho
  have hn : w%512≠46 := by rcases h with h|h|h|h <;> omega
  rcases ho with ho|ho
  · rcases ho with hc|hx
    · unfold J22Rest28RankedCore.Guard at hc
      rcases h with h|h|h|h <;> rw [h] at hc <;> contradiction
    · rcases h with h|h|h|h <;> rw [h] at hx <;> contradiction
  · exact hn ho

theorem disjoint (i : Nat) : ¬ (J22Rest28RankedUnion482.Proposed i ∧ (J22Rest28W78.Proposed i ∨ J22Rest28BookCatalogThree.Proposed i)) := by
  rintro ⟨h,hh⟩
  obtain ⟨w,hw,e⟩ := (J22Rest28RankedUnion482.normalized i).mp h
  rcases hh with ⟨t,ht⟩|⟨v,t,hv,ht⟩
  · have eq : w=78+512*t := J22Rest28RankedUnion.indexed_injective (e.symm.trans ht)
    apply extra_disjoint w _ hw
    exact Or.inl (by rw [eq,residue _ _ (by decide)])
  · have eq : w=v+512*t := J22Rest28RankedUnion.indexed_injective (e.symm.trans ht)
    have hlt : v<512 := by rcases hv with rfl|rfl|rfl <;> decide
    apply extra_disjoint w _ hw
    exact Or.inr (by rw [eq,residue _ _ hlt]; exact hv)

end J22Rest28RankedUnion486
