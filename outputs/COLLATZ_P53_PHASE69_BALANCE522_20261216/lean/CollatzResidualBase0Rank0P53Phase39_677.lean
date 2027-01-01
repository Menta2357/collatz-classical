import P53Phase39
import P53Repair677
import CollatzResidualBase0Rank0P53Phase33_37

namespace CollatzResidualBase0Rank0P53Phase39_677
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase33_37.Prior i ∨ Holdout37.Target i
def Added (i : Nat) : Prop := i%2048=39 ∨ i%2048=677
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Added i)

theorem exterior (rem : Remaining0) (i : Nat) (need : P53Weighted.Need i)
    (old : ¬Prior i) (n39 : i%2048≠39) (n677 : i%2048≠677) : Transfer i := by
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old (fun a => a.elim n39 n677))

theorem pay677 (rem : Remaining0) (i : Nat) (phase : i%2048=677)
    (need : P53Weighted.Need i) : Transfer i := by
  apply P53Repair677.active677 i phase need
  rintro j ⟨allowed,n39,n677⟩ _
  obtain ⟨hn,old,_⟩ := P53Local345.admissible allowed
  exact exterior rem j hn (fun h => h.elim old (fun h => h.elim allowed.2.1 allowed.2.2)) n39 n677

theorem exterior39 (rem : Remaining0) : P53Local353.Exterior := by
  rintro j ⟨need,old⟩ n39
  by_cases phase : j%2048=677
  · exact pay677 rem j phase need
  · exact exterior rem j need old n39 phase

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase33_37.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases phase : Added i
  · rcases phase with h39 | h677
    · exact P53Local353.fromExterior (exterior39 rem) i h39
    · have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
        apply old
        repeat' first | exact h | apply Or.inl
      exact pay677 rem i h677
        ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
          fun h => noPrior (Or.inl h)⟩
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old phase)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase33_37.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase33_37.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Added i)) ↔
      P53Weighted.Need i ∧ ¬Prior i ∧ Added i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh39 (t : Nat) :
    P53Weighted.Need (39+55296*t) ∧ ¬Prior (39+55296*t) ∧ Added (39+55296*t) := by
  obtain ⟨⟨hn,old⟩,phase⟩ := P53Local353.fresh t
  exact ⟨hn,old,Or.inl phase⟩

private theorem fresh677 {i : Nat} (hs : P53Three.Safe i) (ph : i%2048=677) :
    P53Weighted.Need i ∧ ¬Prior i ∧ Added i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at ph <;> omega
  refine ⟨hu.1,?_,Or.inr ph⟩
  rintro ((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev)) | now)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · unfold P53Local322.Target at prev
    omega
  · unfold Holdout37.Target at now
    omega

theorem fresh2725 : P53Weighted.Need 2725 ∧ ¬Prior 2725 ∧ Added 2725 :=
  fresh677 (by unfold P53Three.Safe; decide) (by decide)

theorem fresh4773 : P53Weighted.Need 4773 ∧ ¬Prior 4773 ∧ Added 4773 :=
  fresh677 (by unfold P53Three.Safe; decide) (by decide)

theorem outsideNeed29 : ¬P53Weighted.Need 29 := by
  intro hn
  exact (P53Local322.needTernary hn) (by decide)
end CollatzResidualBase0Rank0P53Phase39_677
