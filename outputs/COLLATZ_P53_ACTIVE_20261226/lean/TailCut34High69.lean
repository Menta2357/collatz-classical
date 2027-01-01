import TailCut34LowRank
namespace TailCut34High69
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open GapSeven205Compose (masks)
open PortNightSeparation (oldRows)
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



theorem branch (s outer : Nat)
    (slack : Slack 1024 outer (A1563Cut34.a (59+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (59+256*s)) := by
  let root : Prog := ⟨1024605861403,4398046511104⟩
  have hre : A1563Cut34.a (59+256*s)=root.at s := by
    change A1563Cut34.a (59+256*s)=1024605861403+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 1024 outer (root.at s) := hre ▸ slack
  let p := 90256731+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (59+256*s)=4165+6144*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Local521.path4165_0 p) (P53Local521.path4165_1 p)).mp hx
    have hp0 : Transfer (4265905+6291456*p) := by
      rw [show 4265905+6291456*p=567846256056241+2437438960041984*s by unfold p; omega]
      exact paid 1024 ⟨567846256056241,2437438960041984⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Local521.path4165_2 p) (P53Local521.path4165_3 p)).mp y0
    have hp1 : Transfer (3599355+5308416*p) := by
      rw [show 3599355+5308416*p=479120278547451+2056589122535424*s by unfold p; omega]
      exact paid 1024 ⟨479120278547451,2056589122535424⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Local521.path4165_4 p) (P53Local521.path4165_5 p)).mp y1
    have hp2 : Transfer (28119+41472*p) := by
      rw [show 28119+41472*p=3743127176151+16067102519808*s by unfold p; omega]
      exact paid 1024 ⟨3743127176151,16067102519808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Local521.path4165_6 p) (P53Local521.path4165_7 p)).mp y2
    have hp3 : Transfer (149971+221184*p) := by
      rw [show 149971+221184*p=19963344939475+85691213438976*s by unfold p; omega]
      exact paid 1024 ⟨19963344939475,85691213438976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Local521.path4165_8 p) (P53Local521.path4165_9 p)).mp y3
    have hp4 : Transfer (199957+294912*p) := by
      rw [show 199957+294912*p=26617793252629+114254951251968*s by unfold p; omega]
      exact paid 1024 ⟨26617793252629,114254951251968⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    exact (P53Three.meeting (P53Local521.path4165_10 p) (P53Local521.path4165_11 p)).mp y4
  · rw [show A1563Cut34.v (59+256*s)=9847322836987+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 1024 ⟨9847322836987,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High69
