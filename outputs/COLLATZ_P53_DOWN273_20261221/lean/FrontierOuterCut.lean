import FrontierOuter
namespace FrontierOuterCut
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (LiveNow Below Rest)
open NineCRT (origin Tri)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
def Cut (i : Nat) : Prop := ∃ u, u%9≠3 ∧ i=origin u
theorem pay (i : Nat) (hc : Cut i) : Below i → Transfer i := by
  obtain ⟨u,h,rfl⟩ := hc
  exact FrontierOuter.transfer u h
theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · apply pay i hit
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩
theorem strict_over_tri : Cut (origin 0) ∧ LiveNow (origin 0) ∧ ¬CentralDomain.FullTri (origin 0) := by
  have hnot : ¬Tri 0 := by unfold Tri NineCRT.idx; decide +kernel
  have inj (v : Nat) (h : origin 0=origin v) : v=0 := by unfold origin NineCRT.idx at h; omega
  refine ⟨⟨0,by decide,rfl⟩,⟨Nine1107Complete.pending 0,?_⟩,?_⟩
  · rintro ⟨v,_,ht,h⟩
    obtain rfl := inj v h
    exact hnot ht
  · rintro ⟨v,ht,h⟩
    obtain rfl := inj v h
    exact hnot ht
#print axioms remaining_iff
#print axioms strict_over_tri
end FrontierOuterCut
