import GapSevenExit103
import GapSkewFast
import GapSkewFastScreen
import CrossCRTUnion
import Entrada545875Between
import Salida545875
import Phase85UnweightedChains
namespace ExactNo58Flex
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

structure FlexSafe (i : Nat) : Prop where
  pos : 0<i
  odd : i%2≠0
  three : i%3≠2
  dyadic : i%8192≠8191
  no15 : i%32≠15
  no58 : ¬Base0Corte58Q12.Removed58 i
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
  have no58 := h.no58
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

def AffineFlex (b s : Nat) : Prop :=
  0<b ∧
  b%Nat.gcd s 2≠0%Nat.gcd s 2 ∧
  b%Nat.gcd s 3≠2%Nat.gcd s 3 ∧
  b%Nat.gcd s 8192≠8191%Nat.gcd s 8192 ∧
  b%Nat.gcd s 32≠15%Nat.gcd s 32 ∧
  b%Nat.gcd s 196608≠45%Nat.gcd s 196608 ∧
  b%Nat.gcd s 128≠103%Nat.gcd s 128 ∧
  b%Nat.gcd s 54≠9%Nat.gcd s 54 ∧
  b%Nat.gcd s 256≠205%Nat.gcd s 256 ∧
  b%Nat.gcd s 512≠343%Nat.gcd s 512 ∧
  b%Nat.gcd s 2048≠443%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠797%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1387%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1431%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1563%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1917%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠683%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1365%Nat.gcd s 2048 ∧
  b%Nat.gcd s 1179648≠771%Nat.gcd s 1179648

instance (b s : Nat) : Decidable (AffineFlex b s) := by
  unfold AffineFlex
  infer_instance

theorem affineFlex (b s t : Nat) (h : AffineFlex b s) (exact58 : ¬Base0Corte58Q12.Removed58 (b+s*t)) : FlexSafe (b+s*t) := by
  rcases h with ⟨hb,odd,three,dyadic,no15,no45,no103,no54,no205,no343,no443,no797,no1387,no1431,no1563,no1917,noA,noG,noD⟩
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P53Three.affineAvoid (t:=t) odd
  · exact P53Three.affineAvoid (t:=t) three
  · exact P53Three.affineAvoid (t:=t) dyadic
  · exact P53Three.affineAvoid (t:=t) no15
  · exact exact58
  · exact P53Three.affineAvoid (t:=t) no45
  · exact P53Three.affineAvoid (t:=t) no103
  · exact P53Three.affineAvoid (t:=t) no54
  · exact P53Three.affineAvoid (t:=t) no205
  · exact P53Three.affineAvoid (t:=t) no343
  · exact P53Three.affineAvoid (t:=t) no443
  · exact P53Three.affineAvoid (t:=t) no797
  · exact P53Three.affineAvoid (t:=t) no1387
  · exact P53Three.affineAvoid (t:=t) no1431
  · exact P53Three.affineAvoid (t:=t) no1563
  · exact P53Three.affineAvoid (t:=t) no1917
  · exact P53Three.affineAvoid (t:=t) noA
  · exact P53Three.affineAvoid (t:=t) noG
  · exact P53Three.affineAvoid (t:=t) noD


end ExactNo58Flex
