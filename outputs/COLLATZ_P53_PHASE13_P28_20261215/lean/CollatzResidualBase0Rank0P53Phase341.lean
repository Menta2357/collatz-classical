import P53Phase341Selector
import CollatzResidualBase0Rank0P53N65

namespace CollatzResidualBase0Rank0P53Phase341
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0P53ThreeMod32 (Prior)
open P53Flex (a)

def Family (i : Nat) : Prop := i%2048=341
def Old (i : Nat) : Prop := CollatzResidualBase0Rank0P53N65.Old i ∨ CollatzResidualBase0Rank0P53N65.Family i
def Remaining0 : Prop := Outside (fun i => Old i ∨ Family i)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53N65.Remaining0 := by
  intro i p nf n443 n205 n343 n38 notOld
  by_cases fam : Family i
  · refine P53Phase341.fromSources ?_ i fam
    intro j hu no3 no341
    obtain ⟨⟨⟨jp,jnf,j443,j205,j343,j38⟩,noPrior⟩,noBlock⟩ := hu
    exact rem j jp jnf j443 j205 j343 j38 (by
      rintro (((((old | phase) | prev) | n1) | n65) | all341)
      · exact old.elim noBlock noPrior
      · exact no3 phase
      · exact no341 (CollatzResidualBase0Rank0P53N17N81.support prev)
      · exact no341 (CollatzResidualBase0Rank0P53N1.support n1)
      · exact no341 (CollatzResidualBase0Rank0P53N65.support n65)
      · exact no341 all341)
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim notOld fam)

theorem remaining_iff : CollatzResidualBase0Rank0P53N65.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53N65.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Old i ∧ (Old i ∨ Family i)) ↔
      P53Weighted.Need i ∧ ¬Old i ∧ Family i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh (t : Nat) :
    P53Weighted.Need (8533+589824*t) ∧ ¬Old (8533+589824*t) ∧ Family (8533+589824*t) := by
  obtain ⟨hu,hp,n3,na⟩ := P53Phase341.live8533 t
  refine ⟨hu.1, ?_, hp⟩
  rintro ((((prior | phase) | ⟨s,e⟩) | ⟨r,e⟩) | ⟨r,e⟩)
  · exact prior.elim hu.1.2 hu.1.1.2
  · exact n3 phase
  · exact na _ e
  · exact na _ e
  · exact na _ e

theorem pending7 : P53Weighted.Need 7 ∧ ¬(Old 7 ∨ Family 7) := by
  obtain ⟨hn,np⟩ := CollatzResidualBase0Rank0P53N65.pending7
  exact ⟨hn,fun h => h.elim np (by unfold Family; decide : ¬Family 7)⟩
end CollatzResidualBase0Rank0P53Phase341
