import P53Phase29

namespace CollatzResidualBase0Rank0P53Phase29
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open P53Local29 (Target Live)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase39_677.Prior i ∨ CollatzResidualBase0Rank0P53Phase39_677.Added i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Target i)

theorem exterior (rem : Remaining0) : P53Local29.Exterior := by
  rintro i ⟨need,old⟩ nt
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old nt)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase39_677.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases phase : Target i
  · have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
      apply old
      repeat' first | exact h | apply Or.inl
    exact P53Local29.fromExterior (exterior rem) i phase
      ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
        fun h => noPrior (Or.inl h)⟩
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old phase)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase39_677.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase39_677.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Target i)) ↔ Live i ∧ Target i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨⟨hn,old⟩,h.resolve_left old⟩
  · rintro ⟨⟨hn,old⟩,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh2077 (t : Nat) : Live (2077+55296*t) ∧ Target (2077+55296*t) :=
  P53Local29.fresh2077 t

theorem fresh4125 (t : Nat) : Live (4125+55296*t) ∧ Target (4125+55296*t) :=
  P53Local29.fresh4125 t

theorem pending217 : Live 217 ∧ ¬Target 217 := by
  have hu : P53Three.U 217 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 217 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 217 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨⟨hu.1,?_⟩,by unfold Target; decide⟩
  rintro ((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last)
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; decide : ¬P53Local322.Target 217) prev
  · exact (by unfold Holdout37.Target; decide : ¬Holdout37.Target 217) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; decide : ¬CollatzResidualBase0Rank0P53Phase39_677.Added 217) last
end CollatzResidualBase0Rank0P53Phase29
