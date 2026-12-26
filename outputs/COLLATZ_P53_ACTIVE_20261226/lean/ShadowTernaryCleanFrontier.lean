import ShadowTernaryNoReserve
import ShadowOdd15And45
import ShadowNeighborLaterBoundaryAll
namespace ShadowTernaryCleanFrontier
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (Supported minH)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailEvenCleanDirect (Clean BoundedClean)
open ShadowTernaryNoReserve (OddNZ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem allClean (a : Nat) : BoundedClean (2^249) a := by
  intro pay
  apply ShadowTernaryNoReserve.bounded a
  intro i nz size
  by_cases ev : i%2=0
  · apply ShadowHistoricalAllEvenFrontier.bounded i (Or.inr ⟨ev,nz⟩)
    intro k cl bound
    exact pay k cl (by omega)
  · by_cases edge : i%8192=8191
    · have div : 64∣i+1 := by omega
      apply ShadowOdd8191High.high i div
      intro k cl bound
      exact pay k cl (by omega)
    · by_cases f : i%32=15
      · apply ShadowOdd15And45.residue15 i f
        intro k cl bound
        exact pay k cl (by omega)
      · by_cases g : i%196608=45
        · apply ShadowOdd15And45.residue45 i g
          intro k cl bound
          exact pay k cl (by omega)
        · exact pay i ⟨by omega,nz,edge,f,g⟩ (by omega)

theorem failure (B outer a : Nat) (s : Slack (B*(2^36*2^249)) outer a)
    (bad : ¬ Transfer a) : ∃ i, Clean i ∧ Slack B outer i ∧ ¬Transfer i := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply allClean a
  intro i odd bound
  apply Classical.byContradiction
  intro bi
  apply no
  refine ⟨i,odd,?_,bi⟩
  have q := Nat.mul_le_mul_left (4096*B) (TailEvenBoundedFailure.price (2^249) a i bound)
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using q) s

def Frontier (B outer : Nat) : Prop :=
  ∃ j, Clean j ∧ Slack B outer j ∧ ¬Transfer j ∧
    (TailCleanLast54.Prior j ∨ j%54=9)

theorem reduce (B outer a : Nat) (hb : 739≤B) (get : Get outer)
    (s : Slack (B*2^321) outer a) (bad : ¬Transfer a) : Frontier B outer := by
  have S : Slack ((B*2^36)*(2^36*2^249)) outer a := by
    rw [show (B*2^36)*(2^36*2^249)=B*2^321 by omega]
    exact s
  obtain ⟨j,cl,size,bj⟩ := failure (B*2^36) outer a S bad
  exact TailCleanLast54.reduce B outer j hb get cl size bj

theorem fusion (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+385)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    Frontier (2^b) root := by
  obtain ⟨m,f,mp,ratio,nbook,mbook⟩ := ShadowNeighborLaterPriceAll.source root q i w u r v h z (b+385) hq he hi hs hu hv hh nform yform endform
  have p : 2^(b+321+64)*(m+5)≤27*root+37 := by
    rw [show b+321+64=b+385 by omega]
    exact ratio
  obtain ⟨j,s,bj⟩ := ShadowNeighborLaterBoundaryAll.cheapBad root m _ _ (b+321) mp p (nbook.trans mbook.symm) bad
  have B : 739≤(2:Nat)^b := Nat.le_trans (by decide : 739≤2^30) (Nat.pow_le_pow_right (by decide) hb)
  apply reduce _ _ j B get _ bj
  rw [←Nat.pow_add]
  exact s
end ShadowTernaryCleanFrontier
