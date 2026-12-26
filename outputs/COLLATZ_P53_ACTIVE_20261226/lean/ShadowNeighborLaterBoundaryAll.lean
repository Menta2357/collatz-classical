import ShadowNeighborLaterPriceAll
import TailSmallOrbitFrontier
import TailRankCounterexample
namespace ShadowNeighborLaterBoundaryAll
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (Supported minH)
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem cheapBad (root m p q b : Nat) (mp : 0<m) (ratio : 2^(b+64)*(m+5)≤27*root+37)
    (meet : orbit (27*root+20) p=orbit m q) (bad : ¬Transfer root) :
    ∃ j, Slack (2^b) root j ∧ ¬Transfer j := by
  have nbad : ¬Converges m := by
    intro cv
    apply bad
    intro _
    have H := (converges_shift m q).mpr cv
    rw [←meet] at H
    exact (converges_shift (27*root+20) p).mp H
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer m mp nbad
  have W : newRank j≤2^36*(2*j+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound j)
  have size : 2*j+1≤342*(m+5) := by omega
  have K : 4096*2^b*newRank j≤(4096*2^36*342)*(2^b*(m+5)) := by
    calc
      _ ≤ (4096*2^b)*(2^36*(2*j+1)) := Nat.mul_le_mul_left _ W
      _ ≤ (4096*2^b)*(2^36*(342*(m+5))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
      _ = _ := by ac_rfl
  have R : 2^64*(2^b*(m+5))≤27*root+37 := by
    rw [Nat.pow_add,show 2^b*2^64*(m+5)=2^64*(2^b*(m+5)) by ac_rfl] at ratio
    exact ratio
  have lower := Shadow17RegionalAdapter.raw root
  refine ⟨j,?_,bj⟩
  unfold Slack
  omega

theorem boundary (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+64)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    TailSmallOrbitFrontier.Boundary (2^b) root := by
  obtain ⟨m,f,mp,ratio,nbook,mbook⟩ := ShadowNeighborLaterPriceAll.source root q i w u r v h z (b+64) hq he hi hs hu hv hh nform yform endform
  obtain ⟨j,slack,bj⟩ := cheapBad root m _ _ b mp ratio (nbook.trans mbook.symm) bad
  have B : 1073741824≤(2:Nat)^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  exact TailSmallOrbitFrontier.finiteBoundary _ _ (TailSmallOrbitPrior.fromSlack _ _ j B get slack bj)
end ShadowNeighborLaterBoundaryAll
