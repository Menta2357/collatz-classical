import P53PairLive
import CollatzResidualBase0Rank0P53Phase341

namespace CollatzResidualBase0Rank0P53Phase1075
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0P53ThreeMod32 (Prior)
open P53Flex (a)

def Family (i : Nat) : Prop := i%2048=1075
def Old (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase341.Old i ∨ CollatzResidualBase0Rank0P53Phase341.Family i
def Remaining0 : Prop := Outside (fun i => Old i ∨ Family i)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase341.Remaining0 := by
  intro i p nf n443 n205 n343 n38 notOld
  by_cases fam : Family i
  · refine P53Pair.phase1075 ?_ i fam
    intro j hu no3 no341 no1075
    obtain ⟨⟨⟨jp,jnf,j443,j205,j343,j38⟩,noPrior⟩,noBlock⟩ := hu
    exact rem j jp jnf j443 j205 j343 j38 (by
      rintro ((((((old | phase) | prev) | n1) | n65) | all341) | all1075)
      · exact old.elim noBlock noPrior
      · exact no3 phase
      · exact no341 (CollatzResidualBase0Rank0P53N17N81.support prev)
      · exact no341 (CollatzResidualBase0Rank0P53N1.support n1)
      · exact no341 (CollatzResidualBase0Rank0P53N65.support n65)
      · exact no341 all341
      · exact no1075 all1075)
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim notOld fam)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase341.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase341.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Old i ∧ (Old i ∨ Family i)) ↔
      P53Weighted.Need i ∧ ¬Old i ∧ Family i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh (t : Nat) :
    P53Weighted.Need (1075+6144*t) ∧ ¬Old (1075+6144*t) ∧ Family (1075+6144*t) := by
  obtain ⟨hu,hp,n3⟩ := P53Pair.live1075 t
  refine ⟨hu.1, ?_, hp⟩
  rintro (((((prior | phase) | prev) | n1) | n65) | all341)
  · exact prior.elim hu.1.2 hu.1.1.2
  · exact n3 phase
  · have := CollatzResidualBase0Rank0P53N17N81.support prev
    omega
  · have := CollatzResidualBase0Rank0P53N1.support n1
    omega
  · have := CollatzResidualBase0Rank0P53N65.support n65
    omega
  · unfold CollatzResidualBase0Rank0P53Phase341.Family at all341
    omega

theorem pending7 : P53Weighted.Need 7 ∧ ¬(Old 7 ∨ Family 7) := by
  obtain ⟨hn,np⟩ := CollatzResidualBase0Rank0P53Phase341.pending7
  exact ⟨hn,fun h => h.elim np (by unfold Family; decide : ¬Family 7)⟩
end CollatzResidualBase0Rank0P53Phase1075
