import P53ThreeRestore

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open A1563Clock (Live)
open P53Three (U IH Down)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The same historical filters as P53Three.Safe, with the exact cylindrical
    exclusion at 45 and the NeighborGuard handled separately. -/
structure FlexSafe (i : Nat) : Prop where
  pos : 0<i
  odd : i%2≠0
  three : i%3≠2
  dyadic : i%2048≠2047
  no15 : i%32≠15
  no58 : i%2048≠1585
  no45 : i%196608≠45
  no103 : i%128≠103
  no54 : i%54≠9
  no205 : i%256≠205
  no343 : i%512≠343
  no443 : i%2048≠443
  no797 : i%2048≠797
  no1387 : i%2048≠1387
  no1431 : i%2048≠1431
  no1563 : i%2048≠1563
  no1917 : i%2048≠1917
  noA : i%2048≠683
  noG : i%2048≠1365
  noD : i%1179648≠771

theorem eligible {i : Nat} (h : FlexSafe i)
    (ng : ¬Fusion701Pruned.NeighborGuard i) : Eligible0 i := by
  refine ⟨?_,?_,ng⟩
  · intro div
    have eq : (i+1)%3=0 := Nat.mod_eq_zero_of_dvd div
    exact h.three (by omega)
  · intro div
    have eq : (i+1)%8192=0 := Nat.mod_eq_zero_of_dvd div
    exact h.dyadic (by omega)

theorem stock {i : Nat} (h : FlexSafe i)
    (ng : ¬Fusion701Pruned.NeighborGuard i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) :
    P53Weighted.Stock i := by
  have odd : i%2=1 := by have ho := h.odd; omega
  have el := eligible h ng
  have no58 : ¬Base0Corte58Q12.Removed58 i :=
    fun hit => h.no58 (P53Three.removed58Exact hit)
  have prior := A7971387.priorNo54 i odd el h.no15 nd h.no45 h.no103 h.no54 no58
  have nj : ¬JointHit i := by
    rintro (h1431 | h1917 | h1387)
    · exact h.no1431 (CollatzResidualBase0Rank0A111431.support h1431)
    · exact h.no1917 h1917
    · exact h.no1387 h1387
  have no797 : ¬Phase797 i := fun e => h.no797 e
  have n38 : ¬A1563R38.Hit i := fun hit => h.no1563 (A1563R38.support hit)
  refine ⟨⟨prior,nf,h.no443,h.no205,h.no343,n38⟩,?_⟩
  rintro ((((core | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49) | (p28 | q37))
  · exact core.elim nj no797
  · exact h.no1563 (A1563Clock.support hit)
  · exact h.no1563 (A1563Cut47.support row)
  · exact h.no1563 (A1563H4.support h4)
  · exact h.no1563 (A1563Cut36.support h36)
  · exact h.no1563 (A1563Cut34.support p34)
  · exact h.no1563 (A1563P53J33Adapter.support j33)
  · exact h.no1563 (A1563J49.support j49)
  · obtain ⟨t,hh,d0,rfl,_,_,_⟩ := p28
    exact h.no1563 (A1563P28Chain119.support t)
  · exact h.no1563 (A1563Q37.support q37)

theorem uOfFlex {i : Nat} (h : FlexSafe i)
    (ng : ¬Fusion701Pruned.NeighborGuard i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) : U i := by
  have st := stock h ng nd nf
  have noBlock : ¬P53Block1365.Block i := by
    intro hit
    have phase : i%2048=1365 := by
      calc
        i%2048=(i%1048576)%2048 := (Nat.mod_mod_of_dvd i (by decide)).symm
        _=1365 := by rw [hit]
    exact h.noG phase
  refine ⟨⟨st,noBlock⟩,?_⟩
  rintro (ha|hg|hd)
  · exact h.noA ha
  · exact h.noG hg
  · exact h.noD hd

theorem neighborTransfer {i : Nat} (h : Fusion701Pruned.NeighborGuard i) :
    Transfer i := by
  rcases h with ⟨a,k,c,rfl,reserve,phase⟩ | ⟨a,k,c,rfl,reserve,phase⟩
  · exact (Base0Neighbors.base0_even_transfer Fusion701Cobertura.stable
      a k c reserve phase).mp
  · exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable
      a k c reserve phase).mp

theorem pay {a i : Nat} (ih : IH a) (h : FlexSafe i) (down : Down a i) :
    Transfer i := by
  by_cases ng : Fusion701Pruned.NeighborGuard i
  · exact neighborTransfer ng
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih i (uOfFlex h ng direct fav) down

end P53Flex
