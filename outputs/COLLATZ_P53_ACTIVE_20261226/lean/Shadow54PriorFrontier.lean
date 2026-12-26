import Shadow54HistoricalComplete
namespace Shadow54PriorFrontier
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
  ∃ j, Clean j ∧ Slack B outer j ∧ ¬Transfer j ∧ TailCleanLast54.Prior j

theorem reduce (B outer : Nat) (f : ShadowTernaryCleanFrontier.Frontier (B*2^54) outer) :
    Frontier B outer := by
  obtain ⟨j,cl,s,bj,pr|r54⟩ := f
  · have s' : Slack B outer j := by
      unfold Slack at *
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (by omega)) s
    exact ⟨j,cl,s',bj,pr⟩
  · obtain ⟨i,ex,s',bi⟩ := Shadow54HistoricalComplete.failure B outer j r54 s bj
    exact ⟨i,ex.1,s',bi,Shadow54HistoricalBase.prior i ex bi⟩

theorem fusion (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+439)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    Frontier (2^b) root := by
  apply reduce
  rw [←Nat.pow_add]
  exact ShadowTernaryCleanFrontier.fusion root q i w u r v h z (b+54) hq (by omega) (by omega) hi hs hu hv hh nform yform endform get bad
end Shadow54PriorFrontier
