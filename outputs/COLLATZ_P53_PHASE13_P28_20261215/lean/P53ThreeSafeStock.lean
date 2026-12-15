import P53ThreeSafeB1

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open A1563Clock (Live)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem stockOfSafe {i : Nat} (h : Safe i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) :
    P53Weighted.Stock i := by
  have n2pre : i%2≠0 := h.2.1
  have odd : i%2=1 := by omega
  have el := eligible i h
  rcases h with ⟨_,n2,n3,n2047,n93,n15,n1585,n45,n103,n54,n205,n343,
    n443,n797,n1387,n1431,n1563,n1917,n683,n1365,nD⟩
  have no58 : ¬Base0Corte58Q12.Removed58 i :=
    fun hit => n1585 (removed58Exact hit)
  have ncyl : i%196608≠45 := by
    intro eq
    apply n45
    calc
      i%2048=(i%196608)%2048 := (Nat.mod_mod_of_dvd i (by decide)).symm
      _=45 := by rw [eq]
  have prior := A7971387.priorNo54 i odd el n15 nd ncyl n103 n54 no58
  have nj : ¬JointHit i := by
    rintro (h1431 | h1917 | h1387)
    · exact n1431 (CollatzResidualBase0Rank0A111431.support h1431)
    · exact n1917 h1917
    · exact n1387 h1387
  have no797 : ¬Phase797 i := fun e => n797 e
  have n38 : ¬A1563R38.Hit i := fun hit => n1563 (A1563R38.support hit)
  refine ⟨⟨prior,nf,n443,n205,n343,n38⟩,?_⟩
  rintro ((((core | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49) | (p28 | q37))
  · exact core.elim nj no797
  · exact n1563 (A1563Clock.support hit)
  · exact n1563 (A1563Cut47.support row)
  · exact n1563 (A1563H4.support h4)
  · exact n1563 (A1563Cut36.support h36)
  · exact n1563 (A1563Cut34.support p34)
  · exact n1563 (A1563P53J33Adapter.support j33)
  · exact n1563 (A1563J49.support j49)
  · obtain ⟨t,h,d0,rfl,_,_,_⟩ := p28
    exact n1563 (A1563P28Chain119.support t)
  · exact n1563 (A1563Q37.support q37)

end P53Three
