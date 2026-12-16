import P53Phase521
import CollatzResidualBase0Rank0P53Phase49

namespace CollatzResidualBase0Rank0P53Phase55_57_69
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open P53Local521 (Target Live)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase49.Prior i ∨ P53Local49.Target i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Target i)

theorem exterior (rem : Remaining0) : P53Local521.Exterior := by
  intro i live nt
  obtain ⟨need,old⟩ := (P53Local521.liveSpec i).mp live
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old nt)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase49.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases phase : Target i
  · have live : Live i :=
      (P53Local521.liveIff i phase).mpr (by
        have need : P53Weighted.Need i := by
          have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
            apply old
            repeat' first | exact h | apply Or.inl
          exact ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
            fun h => noPrior (Or.inl h)⟩
        exact ⟨P53Local322.needTernary need,P53Local521.noNine need⟩)
    exact P53Local521.fromExterior (exterior rem) i phase ((P53Local521.liveSpec i).mp live).1
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old phase)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase49.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase49.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Target i)) ↔ Live i ∧ Target i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨(P53Local521.liveSpec i).mpr ⟨hn,old⟩,h.resolve_left old⟩
  · rintro ⟨live,h⟩
    obtain ⟨hn,old⟩ := (P53Local521.liveSpec i).mp live
    exact ⟨hn,old,Or.inr h⟩

theorem fresh55 (t : Nat) : Live (55+55296*t) ∧ Target (55+55296*t) :=
  P53Local521.fresh55 t

theorem fresh57 (t : Nat) : Live (57+55296*t) ∧ Target (57+55296*t) :=
  P53Local521.fresh57 t

theorem fresh69 (t : Nat) : Live (69+55296*t) ∧ Target (69+55296*t) :=
  P53Local521.fresh69 t

theorem pending73 : Live 73 ∧ ¬Target 73 := by
  have hu : P53Three.U 73 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 73 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 73 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨(P53Local521.liveSpec 73).mpr ⟨hu.1,?_⟩,by unfold Target; decide⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; decide : ¬P53Local322.Target 73) prev
  · exact (by unfold Holdout37.Target; decide : ¬Holdout37.Target 73) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; decide : ¬CollatzResidualBase0Rank0P53Phase39_677.Added 73) last
  · exact (by unfold P53Local29.Target; decide : ¬P53Local29.Target 73) ph29
  · exact (by unfold P53Local376.Target; decide : ¬P53Local376.Target 73) both
  · exact (by unfold P53Local43.Target; decide : ¬P53Local43.Target 73) ph43
  · exact (by unfold P53Local49.Target; decide : ¬P53Local49.Target 73) ph49
end CollatzResidualBase0Rank0P53Phase55_57_69
