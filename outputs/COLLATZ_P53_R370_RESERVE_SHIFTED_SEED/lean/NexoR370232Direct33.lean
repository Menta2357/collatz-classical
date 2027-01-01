import Q19Strict
import NexoR370CommonRankAudit
namespace NexoR370232Direct33
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def O : Prog := ⟨15863524604983164030494231223,15863524604983164030494441472⟩
def K : Prog := ⟨2178523581616950626746225,2178523581616950626746368⟩
theorem ok : Q19Exact.checkLeaf K := by decide +kernel
theorem sep : Q19Exact.separate K := by decide +kernel
theorem gate : AvoidGate K.a K.d := by decide +kernel
theorem price (v : Nat) : newRank (K.at v)<newRank (O.at v) :=
  NexoR370CommonRankAudit.sound ⟨O.a,O.d,K.a,K.d⟩ (by decide +kernel) v
theorem physical (v : Nat) : Transfer (K.at v) → Transfer (O.at v) := by
  intro hk
  have Hx := shift_meet (xp O) 65 (xp K) 49 (by decide +kernel) v
  have Hy := shift_meet (yp K) 65 (yp O) 81 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (hk (Hx H))
theorem pay (v : Nat)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank (O.at v) → Transfer j) : Transfer (O.at v) := by
  apply physical
  apply NexoQ19Strict.payExactStrict ok sep (price v)
  · dsimp [K,Prog.at]; omega
  · exact gate
  · exact get
#print axioms price
#print axioms physical
#print axioms pay
end NexoR370232Direct33
