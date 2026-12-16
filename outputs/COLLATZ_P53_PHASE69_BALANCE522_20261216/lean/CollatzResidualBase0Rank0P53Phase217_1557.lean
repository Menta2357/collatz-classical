import P53Targets376

namespace CollatzResidualBase0Rank0P53Phase217_1557
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open P53Local376 (Target Live)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase29.Prior i ∨ P53Local29.Target i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Target i)

theorem exterior (rem : Remaining0) : P53Local376.Exterior := by
  intro i live nt
  obtain ⟨need,old⟩ := (P53Local376.liveSpec i).mp live
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old nt)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase29.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases phase : Target i
  · exact P53Local376.fromExterior (exterior rem) i phase
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old phase)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase29.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase29.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Target i)) ↔ Live i ∧ Target i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨(P53Local376.liveSpec i).mpr ⟨hn,old⟩,h.resolve_left old⟩
  · rintro ⟨live,h⟩
    obtain ⟨hn,old⟩ := (P53Local376.liveSpec i).mp live
    exact ⟨hn,old,Or.inr h⟩

theorem fresh217 (t : Nat) : Live (217+55296*t) ∧ Target (217+55296*t) :=
  P53Local376.fresh217 t

theorem fresh1557 (t : Nat) : Live (1557+55296*t) ∧ Target (1557+55296*t) :=
  P53Local376.fresh1557 t

theorem pending43 : Live 43 ∧ ¬Target 43 := by
  have hu : P53Three.U 43 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 43 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 43 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨(P53Local376.liveSpec 43).mpr ⟨hu.1,?_⟩,by unfold Target; decide⟩
  rintro (((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29)
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; decide : ¬P53Local322.Target 43) prev
  · exact (by unfold Holdout37.Target; decide : ¬Holdout37.Target 43) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; decide : ¬CollatzResidualBase0Rank0P53Phase39_677.Added 43) last
  · exact (by unfold P53Local29.Target; decide : ¬P53Local29.Target 43) ph29
end CollatzResidualBase0Rank0P53Phase217_1557
