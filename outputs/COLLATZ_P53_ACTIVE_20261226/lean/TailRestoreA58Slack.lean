import RestoreA58
import TailBudget
namespace TailRestoreA58Slack
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open TailBudget (Slack)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
open Base0Corte58Q12 (a58 b58)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def A : Prog := ⟨216853273223859761,288230376151711744⟩
def V : Prog := ⟨(19560894266152483-547)/576,25999348907114496/576⟩
def leaf (b d : Nat) : Prog := ⟨b+d*V.a,d*V.d⟩
theorem vEq (b d s : Nat) : (leaf b d).at s=b+d*V.at s := by
  simp only [leaf,Prog.at,Nat.mul_add,Nat.mul_assoc]
  omega

private theorem price (p : Prog) (s org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤739*A.a) (bd : p.d≤739*A.d)
    (budget : Slack 739 org (A.at s)) : NewDown org (p.at s) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right s bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at s≤739*A.at s := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have hi := AutoRank.upper weights522 p.a p.d s
  rw [w] at hi
  have h := Nat.mul_le_mul_right (2*p.at s+1) hi
  rw [Nat.one_mul] at h
  have lo := Nat.mul_le_mul_right (2*A.at s+1)
    (show 1≤AutoRank.wt weights522 (A.at s) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  apply TailBudget.payDetour 739 org (A.at s) (p.at s) budget
  unfold newRank AutoRank.rank
  exact Nat.le_trans h (Nat.le_trans (by omega) (Nat.mul_le_mul_left 739 lo))

private theorem paid (b d s org : Nat)
    (ok : Q19Exact.checkLeaf (leaf b d)) (sep : Q19Exact.separate (leaf b d))
    (no167 : Q19Exact.neq (leaf b d) 167) (no1021 : Q19Exact.neq (leaf b d) 1021)
    (gate : AvoidGate (leaf b d).a (leaf b d).d)
    (wt : AutoRank.high weights522 (leaf b d).a (leaf b d).d=1)
    (ba : (leaf b d).a≤739*A.a) (bd : (leaf b d).d≤739*A.d)
    (budget : Slack 739 org (A.at s)) (get : Get org) : Transfer (b+d*V.at s) := by
  rw [←vEq]
  exact Q19Exact.payExact (p:=leaf b d) (w:=s) ok sep
    (price _ s org wt ba bd budget)
    ⟨Q19Exact.notPhase s no167,Q19Exact.notPhase s no1021⟩ gate get

private theorem b58pay (s org : Nat) (budget : Slack 739 org (A.at s)) (get : Get org) :
    Transfer (b58 s) := by
  rw [show b58 s=547+576*V.at s by dsimp [b58,V,Prog.at];omega]
  let t := V.at s
  intro hx
  have step0 := (P53Three.meeting (P53M32.row547P00 t) (P53M32.row547P01 t)).mp hx
  have p1 := paid 93499 98304 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step1 := (P53Three.meeting (P53M32.row547P02 t) (P53M32.row547P03 t)).mp (p1 step0)
  have p2 := paid 4487995 4718592 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step2 := (P53Three.meeting (P53M32.row547P04 t) (P53M32.row547P05 t)).mp (p2 step1)
  have p3 := paid 631123 663552 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step3 := (P53Three.meeting (P53M32.row547P06 t) (P53M32.row547P07 t)).mp (p3 step2)
  have p4 := paid 70123 73728 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step4 := (P53Three.meeting (P53M32.row547P08 t) (P53M32.row547P09 t)).mp (p4 step3)
  have p5 := paid 420741 442368 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step5 := (P53Three.meeting (P53M32.row547P10 t) (P53M32.row547P11 t)).mp (p5 step4)
  have p6 := paid 2243955 2359296 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step6 := (P53Three.meeting (P53M32.row547P12 t) (P53M32.row547P13 t)).mp (p6 step5)
  have p7 := paid 140241 147456 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step7 := (P53Three.meeting (P53M32.row547P14 t) (P53M32.row547P15 t)).mp (p7 step6)
  have p8 := paid 3786525 3981312 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step8 := (P53Three.meeting (P53M32.row547P16 t) (P53M32.row547P17 t)).mp (p8 step7)
  have p9 := paid 1682899 1769472 s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) budget get
  have step9 := (P53Three.meeting (P53M32.row547P18 t) (P53M32.row547P19 t)).mp (p9 step8)
  exact step9

theorem restore (s org : Nat) (budget : Slack 739 org (a58 s)) (get : Get org) : Transfer (a58 s) := by
  have hb : Slack 739 org (A.at s) := by simpa [A,Prog.at,a58] using budget
  intro hx
  have b := (P53Three.meeting (Base0Corte58Q12.c58_0_0 s) (Base0Corte58Q12.c58_0_1 s)).mp hx
  have y := b58pay s org hb get b
  exact (P53Three.meeting (Base0Corte58Q12.c58_1_0 s) (Base0Corte58Q12.c58_1_1 s)).mp y

theorem restoreSlack (B s org : Nat) (hb : 739≤B)
    (budget : Slack B org (a58 s)) (get : Get org) : Transfer (a58 s) := by
  apply restore s org _ get
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank (a58 s)) (Nat.mul_le_mul_left 4096 hb)) budget
#print axioms restore
#print axioms restoreSlack
end TailRestoreA58Slack
