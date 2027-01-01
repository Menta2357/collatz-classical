import J22Rest28W46
namespace J22Rest28RankedUnion482
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def Proposed (i : Nat) : Prop :=
  J22Rest28RankedUnion.Proposed i ∨ J22Rest28W46.Proposed i
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
def guard (w : Nat) : Prop := J22Rest28RankedUnion.guard w ∨ w%512=46

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  intro i hi
  rcases hi with h|h
  · exact J22Rest28RankedUnion.solves i h
  · exact J22Rest28W46.solves i h

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  intro hp
  have ho : LiveNow i ∧ ¬Joint1001.Candidate i := by
    rcases hp with h|h
    · exact ⟨((J22Rest28RankedUnion.exact_delta i).mpr h).1, ((J22Rest28RankedUnion.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28W46.exact_delta i).mpr h).1, ((J22Rest28W46.exact_delta i).mpr h).2.1⟩
  exact ⟨ho.1,ho.2,Or.inr hp⟩

theorem normalized (i : Nat) : Proposed i ↔ ∃ w, guard w ∧ i=a w := by
  constructor
  · rintro (h|⟨t,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := (J22Rest28RankedUnion.normalized i).mp h
      exact ⟨w,Or.inl hw,rfl⟩
    · refine ⟨46+512*t,Or.inr ?_,rfl⟩
      rw [Nat.add_mul_mod_self_left]
  rintro ⟨w,hw,rfl⟩
  rcases hw with h|h
  · exact Or.inl ((J22Rest28RankedUnion.normalized _).mpr ⟨w,h,rfl⟩)
  · refine Or.inr ⟨w/512,?_⟩
    have e : w=46+512*(w/512) := by omega
    rw [←e]

theorem disjoint (i : Nat) : ¬ (J22Rest28RankedUnion.Proposed i ∧ J22Rest28W46.Proposed i) := by
  rintro ⟨h,⟨t,rfl⟩⟩
  obtain ⟨w,hw,he⟩ := (J22Rest28RankedUnion.normalized _).mp h
  have e := J22Rest28RankedUnion.indexed_injective he
  rw [←e] at hw
  have hmod : (46+512*t)%512=46 := by rw [Nat.add_mul_mod_self_left]
  rcases hw with hc|hx
  · unfold J22Rest28RankedCore.Guard at hc
    rw [hmod] at hc
    have no : J22Rest28RankedCore.checks 46=false := by decide +kernel
    rw [no] at hc
    contradiction
  · rw [hmod] at hx
    have no : J22Rest28RankedUnion.extra 46=false := by decide +kernel
    rw [no] at hx
    contradiction

end J22Rest28RankedUnion482
