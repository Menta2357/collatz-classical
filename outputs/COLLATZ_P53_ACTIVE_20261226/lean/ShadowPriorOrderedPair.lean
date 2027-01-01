import ShadowPriorRanked
import Shadow54PriorFrontier
import TailSmallOrbitFrontier
namespace ShadowPriorOrderedPair
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (Supported minH)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def Frontier (B outer : Nat) : Prop :=
  ∃ j k, Clean j ∧ TailCleanLast54.Prior j ∧ Slack B outer j ∧ ¬Transfer j ∧
    newRank k<newRank j ∧ Slack B outer k ∧ ¬Transfer k ∧
    ¬TailCleanLast54.Prior k ∧ TailSmallOrbitFrontier.Wall k ∧
    ¬ShadowPriorRanked.Strict54 k ∧ ¬16384∣k+2

theorem ofPrior (B outer : Nat) (hb : 1073741824≤B) (get : Get outer)
    (f : Shadow54PriorFrontier.Frontier B outer) : Frontier B outer := by
  obtain ⟨j,cl,s,bj,pr⟩ := f
  obtain ⟨k,lt,sk,bk,st,np,nh⟩ := ShadowPriorRanked.fromPrior B outer j hb get s bj pr
  exact ⟨j,k,cl,pr,s,bj,lt,sk,bk,np,TailSmallOrbitFrontier.wall k bk np,st,nh⟩

theorem fusion (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+439)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    Frontier (2^b) root := by
  apply ofPrior _ _ (Nat.pow_le_pow_right (by decide : 0<2) hb) get
  exact Shadow54PriorFrontier.fusion root q i w u r v h z b hq he hb hi hs hu hv hh nform yform endform get bad
end ShadowPriorOrderedPair
