import P53Extended37

namespace CollatzResidualBase0Rank0P53Phase33_37
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open Holdout37 (Target)
open P53Local345 (Live)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase1_27_31.Prior i ∨ P53Local322.Target i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Target i)

theorem exterior (rem : Remaining0) : Holdout37.Exterior := by
  intro i need old nt
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old nt)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase1_27_31.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases target : Target i
  · have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
      apply old
      repeat' first | exact h | apply Or.inl
    have need : P53Weighted.Need i :=
      ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
        fun h => noPrior (Or.inl h)⟩
    exact P53Local345.full33and37 (exterior rem) i need target
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old target)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase1_27_31.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase1_27_31.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Target i)) ↔ Live i ∧ Target i :=  by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨⟨hn,old⟩,h.resolve_left old⟩
  · rintro ⟨⟨hn,old⟩,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh (t : Nat) :
    (Live (33+55296*t) ∧ Target (33+55296*t)) ∧
    (Live (37+6144*t) ∧ Target (37+6144*t)) :=
  ⟨⟨P53Local345.fresh33 t, by unfold Target; omega⟩,
    ⟨P53Local345.fresh37 t, by unfold Target; omega⟩⟩

theorem pending39 : P53Weighted.Need 39 ∧ ¬(Prior 39 ∨ Target 39) := by
  have hu : P53Three.U 39 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 39 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 39 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨hu.1,?_⟩
  rintro ((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev)) | now)
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; decide : ¬P53Local322.Target 39) prev
  · exact (by unfold Target; decide : ¬Target 39) now
end CollatzResidualBase0Rank0P53Phase33_37
