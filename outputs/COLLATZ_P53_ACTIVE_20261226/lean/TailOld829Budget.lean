import TailBudget
namespace TailOld829Budget
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open Phase829Books
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem paid (B : Nat) (p root : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (pos : 1≤B) (ba : p.a≤B*root.a) (bd : p.d≤B*root.d)
    (slack : Slack B outer (root.at t)) (get : Get outer) : Transfer (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤B*root.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*root.at t+1)
    (show 1 ≤ AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [wt] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have small : 2*p.at t+1≤B*(2*root.at t+1) := by
    calc
      2*p.at t+1 ≤ 2*(B*root.at t)+1 := by omega
      _ = B*(2*root.at t)+1 := by ac_rfl
      _ ≤ B*(2*root.at t)+B := by omega
      _ = B*(2*root.at t+1) := by rw [Nat.mul_add,Nat.mul_one]
  have price : newRank (p.at t)≤B*newRank (root.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans small (Nat.mul_le_mul_left B lo))
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep
    (TailBudget.payDetour B outer (root.at t) (p.at t) slack price)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get

theorem r1 (B t outer : Nat) (hb : 512≤B) (slack : Slack B outer (r1_a t)) (get : Get outer) :
    Transfer (r1_a t) := by
  let root : Prog := ⟨2877,6144⟩
  have hs : Slack B outer (root.at t) := by exact slack
  have x := paid B ⟨5755,12288⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 5755≤512*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 12288≤512*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have y := paid B ⟨92089,196608⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 92089≤512*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 196608≤512*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  intro hx
  have h1 := (P53Three.meeting (r1_p0 t) (r1_p1 t)).mp hx
  have h2 := x h1
  have h3 := (P53Three.meeting (r1_p2 t) (r1_p3 t)).mp h2
  have h4 := y h3
  exact (P53Three.meeting (r1_p4 t) (r1_p5 t)).mp h4

theorem r0 (B t outer : Nat) (hb : 131072≤B) (slack : Slack B outer (r0_a t)) (get : Get outer) :
    Transfer (r0_a t) := by
  let root : Prog := ⟨829,6144⟩
  have hs : Slack B outer (root.at t) := by exact slack
  have p1 := paid B ⟨19921,147456⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 19921≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 147456≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have p2 := paid B ⟨6799981,50331648⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 6799981≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 50331648≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have p3 := paid B ⟨44821,331776⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 44821≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 331776≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have p4 := paid B ⟨2549733,18874368⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 2549733≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 18874368≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have p5 := paid B ⟨3227017,23887872⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 3227017≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 23887872≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  have p6 := paid B ⟨81591763,603979776⟩ root t outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (Nat.le_trans (by decide +kernel : 81591763≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
    (Nat.le_trans (by decide +kernel : 603979776≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
  intro hx
  have h1 := (P53Three.meeting (r0_p0 t) (r0_p1 t)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (r0_p2 t) (r0_p3 t)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (r0_p4 t) (r0_p5 t)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (r0_p6 t) (r0_p7 t)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (r0_p8 t) (r0_p9 t)).mp h8
  have h10 := p5 h9
  have h11 := (P53Three.meeting (r0_p10 t) (r0_p11 t)).mp h10
  have h12 := p6 h11
  exact (P53Three.meeting (r0_p12 t) (r0_p13 t)).mp h12


#print axioms r1
#print axioms r0
end TailOld829Budget
