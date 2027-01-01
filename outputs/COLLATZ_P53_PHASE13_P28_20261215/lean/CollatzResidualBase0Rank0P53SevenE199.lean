import PhaseSeven
import P53E199SevenTransfer

namespace CollatzResidualBase0Rank0P53SevenE199
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase1075.Old i ∨ CollatzResidualBase0Rank0P53Phase1075.Family i
def Added (i : Nat) : Prop := i%2048=7 ∨ P53E199.Family i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Added i)

theorem disjoint {i : Nat} (h : i%2048=7) : ¬P53E199.Family i := by
  unfold P53E199.Family
  omega

theorem sources (rem : Remaining0) : PhaseSeven.Sources := by
  intro i need old n7 n199
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old (fun a => a.elim n7 n199))

theorem e199Exterior (rem : Remaining0) : P53E199Seven.Exterior := by
  intro i hu n3 n341 n1075 n7 n199
  exact sources rem i hu.1 (PhaseSeven.avoidsParent hu n3 n341 n1075) n7 n199

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase1075.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases h : Added i
  · rcases h with seven | e199
    · exact PhaseSeven.transferFamily (PhaseSeven.restrict (sources rem)) i seven
    · have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False :=
        old (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      have need : P53Weighted.Need i :=
        ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
          fun h => noPrior (Or.inl h)⟩
      have hu : P53Three.U i := by
        refine ⟨need,?_⟩
        unfold P53E199.Family at e199
        unfold P53Three.Removed P53Three.A P53Three.G P53Three.D
        omega
      exact P53E199Seven.transferFamily (e199Exterior rem) i e199 hu
  · exact rem i p nf n443 n205 n343 n38 (fun x => x.elim old h)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase1075.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase1075.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Added i)) ↔
      P53Weighted.Need i ∧ ¬Prior i ∧ Added i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem freshSeven (t : Nat) :
    P53Weighted.Need (7+6144*t) ∧ ¬Prior (7+6144*t) ∧ Added (7+6144*t) := by
  obtain ⟨hn,noOld,phase,_⟩ := PhaseSeven.fresh t
  exact ⟨hn,noOld,Or.inl phase⟩

private theorem liveConcrete {i : Nat} (safe : P53Three.Safe i)
    (small : i=13 ∨ i=199) : P53Three.U i := by
  apply P53Three.uOfSafe safe
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at small <;> omega

theorem fresh199 : P53Weighted.Need 199 ∧ ¬Prior 199 ∧ Added 199 := by
  have hu : P53Three.U 199 := liveConcrete (by unfold P53Three.Safe; decide) (Or.inr rfl)
  exact ⟨hu.1, PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide),
    Or.inr (by unfold P53E199.Family; decide)⟩

theorem pending13 : P53Weighted.Need 13 ∧ ¬(Prior 13 ∨ Added 13) := by
  have hu : P53Three.U 13 := liveConcrete (by unfold P53Three.Safe; decide) (Or.inl rfl)
  exact ⟨hu.1, fun h => h.elim (PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide))
    (by unfold Added P53E199.Family; decide)⟩
end CollatzResidualBase0Rank0P53SevenE199
