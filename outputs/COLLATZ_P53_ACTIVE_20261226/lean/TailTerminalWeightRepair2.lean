import TailTerminalWeightBlockers
import TailTerminalReverseNinePaid
namespace TailTerminalWeightRepair2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
open TailTerminalWeightBlockers (a2 i2 reversed2)
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
def J : Prog := ⟨24117619,1410554953728⟩
def K : Prog := ⟨217058589,12694994583552⟩
def L : Prog := ⟨96470483,5642219814912⟩
def P : Prog := ⟨7528255,440301256704⟩
def Q : Prog := ⟨101631453,5944066965504⟩
def middle : Prog := ⟨9*L.a+8,9*L.d⟩
private theorem paid (p : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d) (wt : AutoRank.high weights522 p.a p.d=1)
    (cap : 4096*(2*p.at t+1)<729*(2*a2.at t+1))
    (size : 2*a2.at t+1≤newRank outer) (get : Get outer) : Transfer (p.at t) := by
  have b := AutoRank.upper weights522 p.a p.d t
  rw [wt] at b
  have hi := Nat.mul_le_mul_right (2*p.at t+1) b
  rw [Nat.one_mul] at hi
  have down : NewDown outer (p.at t) := by
    unfold NewDown newRank AutoRank.rank at *
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi)
      (Nat.lt_of_lt_of_le cap (Nat.mul_le_mul_left _ size))
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep down
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get
  
theorem repair (t outer : Nat) (size : 2*a2.at t+1≤newRank outer)
    (get : Get outer) : Transfer (a2.at t) := by
  have pj := paid J t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [J,a2,Prog.at]; omega) size get
  have pk := paid K t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [K,a2,Prog.at]; omega) size get
  have pp := paid P t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [P,a2,Prog.at]; omega) size get
  have pq := paid Q t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [Q,a2,Prog.at]; omega) size get
  have c1 := shift_meet (yp i2) 0 (xp J) 4 (by decide +kernel) t
  have c2 := shift_meet (yp J) 13 (xp K) 13 (by decide +kernel) t
  have c3 := shift_meet (yp K) 9 (xp L) 11 (by decide +kernel) t
  have c4 := shift_meet (xp L) 4 middle 4 (by decide +kernel) t
  have c5 := shift_meet middle 4 (xp P) 13 (by decide +kernel) t
  have c6 := shift_meet (yp P) 10 (xp Q) 9 (by decide +kernel) t
  have c7 := shift_meet (yp Q) 15 (yp L) 7 (by decide +kernel) t
  have c8 := shift_meet (yp L) 9 (xp i2) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at c1 c2 c3 c6 c8
  rw [xp_at] at c4 c5
  rw [yp_at,yp_at] at c7
  exact (reversed2 t).mpr (fun h => c8 (c7 (pq (c6 (pp (c5 (c4 (c3 (pk (c2 (pj (c1 h))))))))))))
#print axioms repair
end TailTerminalWeightRepair2
