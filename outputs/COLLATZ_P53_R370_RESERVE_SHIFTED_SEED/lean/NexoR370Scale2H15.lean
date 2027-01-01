import NexoR370ProjectedSevenLocal
namespace NexoR370Scale2H15
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def O0 : Prog := ⟨27*5119,27*32768⟩
def K0 : Prog := ⟨2*5119-1,2*32768⟩
theorem physicalCommon (v : Nat) : Transfer (K0.at v) → Transfer (O0.at v) := by
  intro hk
  have Hx := shift_meet (xp O0) 11 (xp K0) 12 (by decide +kernel) v
  have Hy := shift_meet (yp K0) 16 (yp O0) 15 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (hk (Hx H))
def O : Prog := ⟨24026085,214990848⟩
def K : Prog := ⟨1779709,15925248⟩
theorem physical (v : Nat) : Transfer (K.at v) → Transfer (O.at v) := by
  intro hk
  have Hx := shift_meet (xp O) 11 (xp K) 12 (by decide +kernel) v
  have Hy := shift_meet (yp K) 16 (yp O) 15 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (hk (Hx H))
theorem leafOK : NexoR370ProjectedSevenLocal.LeafOK O K := by decide +kernel
theorem pay (v : Nat)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank (O.at v) → Transfer j) : Transfer (O.at v) :=
  physical v (NexoR370ProjectedSevenLocal.leaf O K v leafOK get)
#print axioms physicalCommon
#print axioms physical
#print axioms pay
end NexoR370Scale2H15
