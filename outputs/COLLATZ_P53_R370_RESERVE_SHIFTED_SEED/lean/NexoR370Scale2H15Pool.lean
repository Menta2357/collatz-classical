import NexoR370Scale2H15
namespace NexoR370Scale2H15Pool
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def rs : List Nat := [0,2,3,5,6,8,9,11,12,14,15,17,18,21,23,24,26]
def O (r : Nat) : Prog := ⟨27*(5119+32768*r),27*32768*27⟩
def K (r : Nat) : Prog := ⟨2*(5119+32768*r)-1,2*32768*27⟩
theorem allOK : rs.all (fun r => decide (NexoR370ProjectedSevenLocal.LeafOK (O r) (K r)))=true := by
  decide +kernel
theorem pay (r : Nat) (hr : r∈rs) (v : Nat)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank ((O r).at v) → Transfer j) : Transfer ((O r).at v) := by
  have ok := of_decide_eq_true (List.all_eq_true.mp allOK r hr)
  have leaf := NexoR370ProjectedSevenLocal.leaf (O r) (K r) v ok get
  have ek : (K r).at v=NexoR370Scale2H15.K0.at (r+27*v) := by
    dsimp [K,NexoR370Scale2H15.K0,Prog.at]; omega
  have eo : (O r).at v=NexoR370Scale2H15.O0.at (r+27*v) := by
    dsimp [O,NexoR370Scale2H15.O0,Prog.at]; omega
  rw [ek] at leaf
  rw [eo]
  exact NexoR370Scale2H15.physicalCommon _ leaf
#print axioms allOK
#print axioms pay
end NexoR370Scale2H15Pool
