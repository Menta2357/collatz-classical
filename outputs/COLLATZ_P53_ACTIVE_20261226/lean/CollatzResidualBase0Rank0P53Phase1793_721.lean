import Post1793

namespace CollatzResidualBase0Rank0P53Phase1793_721
open CollatzCharacterBridge.CoberturaInverted

def Remaining0 : Prop := CentralBridge.Rest Post1793.Candidate

theorem remaining_iff : CollatzResidualBase0Rank0P53No1873.Remaining0 ↔ Remaining0 :=
  Post1793.parent_remaining_iff

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53No1873.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53No1873.convergence_iff_remaining.trans remaining_iff

theorem disjoint (i : Nat) (h : Post1793.Cut i) : ¬No1793.Cut i := by
  have fresh := (Post1793.exact_delta i).mpr h
  exact fun hk => fresh.2.1 (Or.inr hk)

theorem exact_delta (i : Nat) :
    (CentralBridge.LiveNow i ∧ ¬No1873.Candidate i ∧ Post1793.Candidate i) ↔
      No1793.Cut i ∨ Post1793.Cut i := by
  constructor
  · rintro ⟨hl,old,hk | hp⟩
    · exact Or.inl ((No1793.exact_delta i).mp ⟨hl,old,hk⟩)
    · exact Or.inr hp
  · rintro (hk | hp)
    · obtain ⟨hl,old,h⟩ := (No1793.exact_delta i).mpr hk
      exact ⟨hl,old,Or.inl h⟩
    · obtain ⟨hl,old,h⟩ := (Post1793.exact_delta i).mpr hp
      exact ⟨hl,fun q => old (Or.inl q),h⟩

end CollatzResidualBase0Rank0P53Phase1793_721
