import TailH200P8CleanV2
import Q19Exact
namespace TailH200P8Admission
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open TailBudget (Slack)
open Rest28Triple (Get)
open TailH200JointBypass (p8)
open TailH200P8CleanV2 (i m)
set_option maxHeartbeats 1500000
def p : Prog := ⟨28183,82944⟩
theorem ok : Q19Exact.checkLeaf p := by decide +kernel
theorem sep : Q19Exact.separate p := by decide +kernel
theorem gate : JointGate92V7Last22Guard.AvoidGate p.a p.d := by decide +kernel
theorem off (v : Nat) : p.at v%2048≠167 ∧ p.at v%2048≠1021 := by
  exact ⟨Q19Exact.notPhase v (by decide +kernel),Q19Exact.notPhase v (by decide +kernel)⟩

theorem paid (B outer v : Nat) (hb : 0<B) (s : Slack B outer (p8.at v)) (get : Get outer) :
    Transfer (i v) := by
  have d := TailH200P8CleanV2.sourceRank v
  have small : newRank (i v)≤newRank (p8.at v) := by unfold NewDown at d;omega
  have H : 4096*newRank (p8.at v)<729*newRank outer := by
    unfold Slack at s
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank (p8.at v)) (by omega)) s
  have price : NewDown outer (p.at v) := by
    unfold NewDown
    change 4096*newRank (i v)<729*newRank outer
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 small) H
  exact Q19Exact.payExact ok sep price (off v) gate get

theorem reduced (B outer v : Nat) (hb : 0<B) (s : Slack (B*2^33) outer (p8.at v))
    (get : Get outer) (bad : ¬Transfer (p8.at v)) :
    ∃ j, Slack B outer j ∧ ¬Transfer j := by
  rcases TailH200P8CleanV2.exterior B outer v s bad with h|h
  · exact (h.2.2 (paid (B*2^33) outer v (Nat.mul_pos hb (by decide)) s get)).elim
  · exact h
end TailH200P8Admission
