import ShadowNeighborLaterBoundaryAll
import TailH200TernaryFinalFrontier
namespace ShadowNeighborLaterH200Fusion
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (Supported minH)
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem fusion (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+73)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    TailH200TernaryFinalFrontier.Frontier (2^b) root := by
  obtain ⟨j,s,bj,wj,nd⟩ := ShadowNeighborLaterBoundaryAll.boundary root q i w u r v h z (b+9)
      hq (by omega) (by omega) hi hs hu hv hh nform yform endform get bad
  have B : 97≤(2:Nat)^b := Nat.le_trans (by decide : 97≤2^30) (Nat.pow_le_pow_right (by decide) hb)
  apply TailH200TernaryFinalFrontier.replace _ _ B get
  refine ⟨j,?_,bj,wj,nd⟩
  have hp : (2:Nat)^b*384≤2^(b+9) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (by decide)
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (Nat.mul_le_mul_left 4096 hp)) s
end ShadowNeighborLaterH200Fusion
