import RestoreA58
import P53Routes49
namespace RestorePhase49
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def A : Prog := ⟨2097,6144⟩
private theorem price (p : Prog) (s org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤3890*A.a) (bd : p.d≤3890*A.d)
    (budget : 24000*A.at s≤org) : NewDown org (p.at s) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right s bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at s≤3890*A.at s := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have pos : 0<A.at s := Nat.lt_of_lt_of_le (by decide : 0<A.a) (Nat.le_add_right _ _)
  have small : 4096*(2*p.at s+1)<729*(2*org+1) := by omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d s
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*p.at s+1) bd
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))


private theorem paid (p : Prog) (s org : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤3890*A.a) (bd : p.d≤3890*A.d)
    (budget : 24000*A.at s≤org) (get : Get org) : Transfer (p.at s) :=
  Q19Exact.payExact (p:=p) (w:=s) ok sep
    (price _ s org wt ba bd budget)
    ⟨Q19Exact.notPhase s no167,Q19Exact.notPhase s no1021⟩ gate get

theorem restore (s org : Nat) (budget : 24000*(2097+6144*s)≤org) (get : Get org) :
    Transfer (2097+6144*s) := by
  have hb : 24000*A.at s≤org := by simpa [A,Prog.at] using budget
  intro hx
  have step0 := (P53Three.meeting (P53Local49.path2097_0 s) (P53Local49.path2097_1 s)).mp hx
  have p1 := paid ⟨134257,393216⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
  have step1 := (P53Three.meeting (P53Local49.path2097_2 s) (P53Local49.path2097_3 s)).mp (p1 step0)
  have p2 := paid ⟨1074061,3145728⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
  have step2 := (P53Three.meeting (P53Local49.path2097_4 s) (P53Local49.path2097_5 s)).mp (p2 step1)
  have p3 := paid ⟨8156155,23887872⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
  have step3 := (P53Three.meeting (P53Local49.path2097_6 s) (P53Local49.path2097_7 s)).mp (p3 step2)
  have p4 := paid ⟨75519,221184⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
  have step4 := (P53Three.meeting (P53Local49.path2097_8 s) (P53Local49.path2097_9 s)).mp (p4 step3)
  have p5 := paid ⟨805543,2359296⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
  have step5 := (P53Three.meeting (P53Local49.path2097_10 s) (P53Local49.path2097_11 s)).mp (p5 step4)
  exact step5
#print axioms restore
end RestorePhase49
