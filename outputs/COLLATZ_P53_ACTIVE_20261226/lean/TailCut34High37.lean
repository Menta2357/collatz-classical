import TailCut34LowRank
namespace TailCut34High37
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
    (slack : Slack 8192 outer (A1563Cut34.a (239+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (239+256*s)) := by
  let root : Prog := ⟨4116982314523,4398046511104⟩
  have hre : A1563Cut34.a (239+256*s)=root.at s := by
    change A1563Cut34.a (239+256*s)=4116982314523+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 8192 outer (root.at s) := hre ▸ slack
  let p := 362661763+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (239+256*s)=37+6144*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Local345.path1_00 p) (P53Local345.path1_01 p)).mp hx
    have hp0 : Transfer (19417+3145728*p) := by
      rw [show 19417+3145728*p=1140835262417881+1218719480020992*s by unfold p; omega]
      exact paid 8192 ⟨1140835262417881,1218719480020992⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Local345.path1_02 p) (P53Local345.path1_03 p)).mp y0
    have hp1 : Transfer (331771+53747712*p) := by
      rw [show 331771+53747712*p=19492239991468027+20822964865671168*s by unfold p; omega]
      exact paid 8192 ⟨19492239991468027,20822964865671168⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Local345.path1_04 p) (P53Local345.path1_05 p)).mp y1
    have hp2 : Transfer (1819+294912*p) := by
      rw [show 1819+294912*p=106953305851675+114254951251968*s by unfold p; omega]
      exact paid 8192 ⟨106953305851675,114254951251968⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Local345.path1_06 p) (P53Local345.path1_07 p)).mp y2
    have hp3 : Transfer (12283+1990656*p) := by
      rw [show 12283+1990656*p=721934814498811+771220920950784*s by unfold p; omega]
      exact paid 8192 ⟨721934814498811,771220920950784⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Local345.path1_08 p) (P53Local345.path1_09 p)).mp y3
    have hp4 : Transfer (907+147456*p) := by
      rw [show 907+147456*p=53476652925835+57127475625984*s by unfold p; omega]
      exact paid 8192 ⟨53476652925835,57127475625984⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53Local345.path1_10 p) (P53Local345.path1_11 p)).mp y4
    have hp5 : Transfer (7261+1179648*p) := by
      rw [show 7261+1179648*p=427813223406685+457019805007872*s by unfold p; omega]
      exact paid 8192 ⟨427813223406685,457019805007872⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    have x6 := (P53Three.meeting (P53Local345.path1_12 p) (P53Local345.path1_13 p)).mp y5
    have hp6 : Transfer (2721+442368*p) := by
      rw [show 2721+442368*p=160429958777505+171382426877952*s by unfold p; omega]
      exact paid 8192 ⟨160429958777505,171382426877952⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y6 := hp6 x6
    exact (P53Three.meeting (P53Local345.path1_14 p) (P53Local345.path1_15 p)).mp y6
  · rw [show A1563Cut34.v (239+256*s)=39567657664507+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 8192 ⟨39567657664507,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High37
