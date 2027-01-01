import TailTerminalWeightRepair2
namespace TailTerminalSpikeHoldout
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
def A : Prog := ⟨3009783422,19791209299968⟩
def B : Prog := ⟨4227180158,158329674399744⟩
def J : Prog := ⟨84745741,557256278016⟩
def K : Prog := ⟨95338963,626913312768⟩
def M : Prog := ⟨4469013,29386561536⟩
def N : Prog := ⟨33475411,1253826625536⟩
private theorem paid (p root : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d) (wt : AutoRank.high weights522 p.a p.d=1)
    (cap : 4096*(2*p.at t+1)<729*(2*root.at t+1))
    (size : 2*root.at t+1≤newRank outer) (get : Get outer) : Transfer (p.at t) := by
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
  
theorem case5102 (t outer : Nat) (size : 2*A.at t+1≤newRank outer)
    (get : Get outer) : Transfer (A.at t) := by
  have hj := paid J A t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [J,A,Prog.at]; omega) size get
  have hk := paid K A t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [K,A,Prog.at]; omega) size get
  have hm := paid M A t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [M,A,Prog.at]; omega) size get
  have c1 := shift_meet (xp A) 30 (xp J) 9 (by decide +kernel) t
  have c2 := shift_meet (yp J) 16 (xp K) 13 (by decide +kernel) t
  have c3 := shift_meet (yp K) 9 (xp M) 3 (by decide +kernel) t
  have c4 := shift_meet (yp M) 0 (yp A) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at c1
  rw [yp_at,xp_at] at c2 c3
  rw [yp_at,yp_at] at c4
  exact fun h => c4 (hm (c3 (hk (c2 (hj (c1 h))))))

theorem case7166 (t outer : Nat) (size : 2*B.at t+1≤newRank outer)
    (get : Get outer) : Transfer (B.at t) := by
  have hn := paid N B t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp [N,B,Prog.at]; omega) size get
  have c1 := shift_meet (xp B) 33 (xp N) 7 (by decide +kernel) t
  have c2 := shift_meet (yp N) 7 (yp B) 33 (by decide +kernel) t
  rw [xp_at,xp_at] at c1
  rw [yp_at,yp_at] at c2
  exact fun h => c2 (hn (c1 h))
#print axioms case5102
#print axioms case7166
end TailTerminalSpikeHoldout
