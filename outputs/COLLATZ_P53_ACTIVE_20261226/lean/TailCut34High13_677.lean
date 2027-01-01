import TailCut34LowRank
namespace TailCut34High13_677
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



theorem r13 (s outer : Nat)
    (slack : Slack 1024 outer (A1563Cut34.a (246+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (246+256*s)) := by
  let root : Prog := ⟨4237241398811,4398046511104⟩
  have hre : A1563Cut34.a (246+256*s)=root.at s := by
    change A1563Cut34.a (246+256*s)=4237241398811+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 1024 outer (root.at s) := hre ▸ slack
  let p := 1119765876+1162261467*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (246+256*s)=13+2048*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (Phase13.p00 p) (Phase13.p01 p)).mp hx
    have hp0 : Transfer (1345+196608*p) := by
      rw [show 1345+196608*p=220154929349953+228509902503936*s by unfold p; omega]
      exact paid 1024 ⟨220154929349953,228509902503936⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (Phase13.p02 p) (Phase13.p03 p)).mp y0
    have hp1 : Transfer (24223+3538944*p) := by
      rw [show 24223+3538944*p=3962788728299167+4113178245070848*s by unfold p; omega]
      exact paid 1024 ⟨3962788728299167,4113178245070848⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (Phase13.p04 p) (Phase13.p05 p)).mp y1
    have hp2 : Transfer (2269+331776*p) := by
      rw [show 2269+331776*p=371511443278045+385610460475392*s by unfold p; omega]
      exact paid 1024 ⟨371511443278045,385610460475392⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (Phase13.p06 p) (Phase13.p07 p)).mp y2
    have hp3 : Transfer (93+13824*p) := by
      rw [show 93+13824*p=15479643469917+16067102519808*s by unfold p; omega]
      exact paid 1024 ⟨15479643469917,16067102519808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    exact (P53Three.meeting (Phase13.p08 p) (Phase13.p09 p)).mp y3
  · rw [show A1563Cut34.v (246+256*s)=40723448463355+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 1024 ⟨40723448463355,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms r13
theorem r677 (s outer : Nat)
    (slack : Slack 8192 outer (A1563Cut34.a (223+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (223+256*s)) := by
  let root : Prog := ⟨3842104407579,4398046511104⟩
  have hre : A1563Cut34.a (223+256*s)=root.at s := by
    change A1563Cut34.a (223+256*s)=3842104407579+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 8192 outer (root.at s) := hre ▸ slack
  let p := 338447982+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (223+256*s)=2725+6144*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Repair677.path1_0 p) (P53Repair677.path1_1 p)).mp hx
    have hp0 : Transfer (348913+786432*p) := by
      rw [show 348913+786432*p=266166323729137+304679870005248*s by unfold p; omega]
      exact paid 8192 ⟨266166323729137,304679870005248⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Repair677.path1_2 p) (P53Repair677.path1_3 p)).mp y0
    have hp1 : Transfer (1570111+3538944*p) := by
      rw [show 1570111+3538944*p=1197748456781119+1371059415023616*s by unfold p; omega]
      exact paid 8192 ⟨1197748456781119,1371059415023616⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Repair677.path1_4 p) (P53Repair677.path1_5 p)).mp y1
    have hp2 : Transfer (7065501+15925248*p) := by
      rw [show 7065501+15925248*p=5389868055515037+6169767367606272*s by unfold p; omega]
      exact paid 8192 ⟨5389868055515037,6169767367606272⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Repair677.path1_6 p) (P53Repair677.path1_7 p)).mp y2
    have hp3 : Transfer (33495649+75497472*p) := by
      rw [show 33495649+75497472*p=25551967077997153+29249267520503808*s by unfold p; omega]
      exact paid 8192 ⟨25551967077997153,29249267520503808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Repair677.path1_8 p) (P53Repair677.path1_9 p)).mp y3
    have hp4 : Transfer (2093473+4718592*p) := by
      rw [show 2093473+4718592*p=1596997942374817+1828079220031488*s by unfold p; omega]
      exact paid 8192 ⟨1596997942374817,1828079220031488⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53Repair677.path1_10 p) (P53Repair677.path1_11 p)).mp y4
    have hp5 : Transfer (2791291+6291456*p) := by
      rw [show 2791291+6291456*p=2129330589833083+2437438960041984*s by unfold p; omega]
      exact paid 8192 ⟨2129330589833083,2437438960041984⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    have x6 := (P53Three.meeting (P53Repair677.path1_12 p) (P53Repair677.path1_13 p)).mp y5
    have hp6 : Transfer (147193+331776*p) := by
      rw [show 147193+331776*p=112288917823225+128536820158464*s by unfold p; omega]
      exact paid 8192 ⟨112288917823225,128536820158464⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y6 := hp6 x6
    exact (P53Three.meeting (P53Repair677.path1_14 p) (P53Repair677.path1_15 p)).mp y6
  · rw [show A1563Cut34.v (223+256*s)=36925850124283+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 8192 ⟨36925850124283,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms r677
end TailCut34High13_677
