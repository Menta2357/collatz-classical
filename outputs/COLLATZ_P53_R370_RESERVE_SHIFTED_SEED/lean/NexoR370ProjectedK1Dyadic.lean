import Q19Strict
import NexoR370CommonRankAudit
namespace NexoR370ProjectedK1Dyadic
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def O0 : Prog := ⟨27*(2^32-34),27*2^32⟩
def K0 : Prog := ⟨2^32-35,2^32⟩
theorem physicalCommon (v : Nat) : Transfer (K0.at v) → Transfer (O0.at v) := by
  intro hk
  have Hx := shift_meet (xp O0) 13 (xp K0) 13 (by decide +kernel) v
  have Hy := shift_meet (yp K0) 32 (yp O0) 32 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (hk (Hx H))
def O : Prog := ⟨865329343415450730,2218611106740436992⟩
def K : Prog := ⟨32049234941312989,82170781731127296⟩
theorem ok : Q19Exact.checkLeaf K := by decide +kernel
theorem sep : Q19Exact.separate K := by decide +kernel
theorem gate : AvoidGate K.a K.d := by decide +kernel
theorem price (v : Nat) : newRank (K.at v)<newRank (O.at v) :=
  NexoR370CommonRankAudit.sound ⟨O.a,O.d,K.a,K.d⟩ (by decide +kernel) v
theorem physical (v : Nat) : Transfer (K.at v) → Transfer (O.at v) := by
  intro hk
  have Hx := shift_meet (xp O) 13 (xp K) 13 (by decide +kernel) v
  have Hy := shift_meet (yp K) 32 (yp O) 32 (by decide +kernel) v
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
#print axioms physicalCommon
#print axioms price
#print axioms physical
#print axioms pay
end NexoR370ProjectedK1Dyadic
