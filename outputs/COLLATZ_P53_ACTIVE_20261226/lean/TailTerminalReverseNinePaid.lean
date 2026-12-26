import TailTerminalAdaptiveTwoOdd
namespace TailTerminalReverseNinePaid
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem paid (p q : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d) (wt : AutoRank.high weights522 p.a p.d=1)
    (rel : 3*p.at t=q.at t+11)
    (slack : 4096*(2*q.at t+25)<3*729*newRank outer) (get : Get outer) :
    Transfer (p.at t) := by
  have b := AutoRank.upper weights522 p.a p.d t
  rw [wt] at b
  have hi := Nat.mul_le_mul_right (2*p.at t+1) b
  rw [Nat.one_mul] at hi
  have H : 4096*(2*p.at t+1)<729*newRank outer := by omega
  have down : NewDown outer (p.at t) := by
    unfold NewDown newRank AutoRank.rank at *
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) H
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep down
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get

def q0 : Prog := ⟨11566,18432⟩
def p0 : Prog := ⟨3859,6144⟩
def q1 : Prog := ⟨17710,55296⟩
def p1 : Prog := ⟨5907,18432⟩
def q7 : Prog := ⟨54574,55296⟩
def p7 : Prog := ⟨18195,18432⟩
def high (q : Prog) : Prog := ⟨9*q.a+2,9*q.d⟩
theorem highAt (q : Prog) (t : Nat) : (high q).at t=9*q.at t+2 := by
  dsimp [high,Prog.at]; rw [Nat.mul_add,←Nat.mul_assoc]; omega
theorem row0 (t outer : Nat) (slack : 4096*(2*q0.at t+25)<3*729*newRank outer) (get : Get outer) :
    Converges (9*q0.at t+2) → Converges (q0.at t) := by
  have p := paid p0 q0 t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [p0,q0,Prog.at]; omega) slack get
  have L := shift_meet (high q0) 11 (xp p0) 11 (by decide +kernel) t
  have R := shift_meet (yp p0) 11 q0 11 (by decide +kernel) t
  rw [highAt,xp_at] at L
  rw [yp_at] at R
  exact fun h => R (p (L h))
theorem row1 (t outer : Nat) (slack : 4096*(2*q1.at t+25)<3*729*newRank outer) (get : Get outer) :
    Converges (9*q1.at t+2) → Converges (q1.at t) := by
  have p := paid p1 q1 t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [p1,q1,Prog.at]; omega) slack get
  have L := shift_meet (high q1) 11 (xp p1) 11 (by decide +kernel) t
  have R := shift_meet (yp p1) 11 q1 11 (by decide +kernel) t
  rw [highAt,xp_at] at L
  rw [yp_at] at R
  exact fun h => R (p (L h))
theorem row7 (t outer : Nat) (slack : 4096*(2*q7.at t+25)<3*729*newRank outer) (get : Get outer) :
    Converges (9*q7.at t+2) → Converges (q7.at t) := by
  have p := paid p7 q7 t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [p7,q7,Prog.at]; omega) slack get
  have L := shift_meet (high q7) 11 (xp p7) 11 (by decide +kernel) t
  have R := shift_meet (yp p7) 11 q7 11 (by decide +kernel) t
  rw [highAt,xp_at] at L
  rw [yp_at] at R
  exact fun h => R (p (L h))
#print axioms row0
#print axioms row1
#print axioms row7
end TailTerminalReverseNinePaid
