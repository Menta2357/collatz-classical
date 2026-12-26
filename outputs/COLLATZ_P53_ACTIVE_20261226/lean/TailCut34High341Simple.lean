import TailCut34LowRank
namespace TailCut34High341Simple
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



theorem row5mod8 (s outer : Nat)
    (slack : Slack 256 outer (A1563Cut34.a (321+2048*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (321+2048*s)) := by
  let root : Prog := ⟨5525731587611,35184372088832⟩
  have hre : A1563Cut34.a (321+2048*s)=root.at s := by
    change A1563Cut34.a (321+2048*s)=5525731587611+35184372088832*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 256 outer (root.at s) := hre ▸ slack
  let p := 182534020+1162261467*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (321+2048*s)=10581+16384*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Phase341.row5mod8P00 p) (P53Phase341.row5mod8P01 p)).mp hx
    have hp0 : Transfer (35719+55296*p) := by
      rw [show 35719+55296*p=10093401205639+64268410079232*s by unfold p; omega]
      exact paid 256 ⟨10093401205639,64268410079232⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Phase341.row5mod8P02 p) (P53Phase341.row5mod8P03 p)).mp y0
    have hp1 : Transfer (1285909+1990656*p) := by
      rw [show 1285909+1990656*p=363362443403029+2313662762852352*s by unfold p; omega]
      exact paid 256 ⟨363362443403029,2313662762852352⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Phase341.row5mod8P04 p) (P53Phase341.row5mod8P05 p)).mp y1
    have hp2 : Transfer (241107+373248*p) := by
      rw [show 241107+373248*p=68130458138067+433811768034816*s by unfold p; omega]
      exact paid 256 ⟨68130458138067,433811768034816⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Phase341.row5mod8P06 p) (P53Phase341.row5mod8P07 p)).mp y2
    have hp3 : Transfer (47623+73728*p) := by
      rw [show 47623+73728*p=13457868274183+85691213438976*s by unfold p; omega]
      exact paid 256 ⟨13457868274183,85691213438976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Phase341.row5mod8P08 p) (P53Phase341.row5mod8P09 p)).mp y3
    have hp4 : Transfer (380989+589824*p) := by
      rw [show 380989+589824*p=107662946193469+685529707511808*s by unfold p; omega]
      exact paid 256 ⟨107662946193469,685529707511808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    exact (P53Three.meeting (P53Phase341.row5mod8P10 p) (P53Phase341.row5mod8P11 p)).mp y4
  · rw [show A1563Cut34.v (321+2048*s)=53106921308155+338151365148672*s by unfold A1563Cut34.v; omega]
    exact paid 256 ⟨53106921308155,338151365148672⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms row5mod8
theorem row1mod16 (s outer : Nat)
    (slack : Slack 256 outer (A1563Cut34.a (1345+4096*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (1345+4096*s)) := by
  let root : Prog := ⟨23117917632027,70368744177664⟩
  have hre : A1563Cut34.a (1345+4096*s)=root.at s := by
    change A1563Cut34.a (1345+4096*s)=23117917632027+70368744177664*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 256 outer (root.at s) := hre ▸ slack
  let p := 381832377+1162261467*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (1345+4096*s)=2389+32768*p by unfold A1563Cut34.u p; omega]
    intro hx
    exact (P53Three.meeting (P53Phase341.row1mod16P00 p) (P53Phase341.row1mod16P01 p)).mp hx
  · rw [show A1563Cut34.v (1345+4096*s)=222182603882491+676302730297344*s by unfold A1563Cut34.v; omega]
    exact paid 256 ⟨222182603882491,676302730297344⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms row1mod16
theorem row73mod96 (s outer : Nat)
    (slack : Slack 256 outer (A1563Cut34.a (3393+8192*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (3393+8192*s)) := by
  let root : Prog := ⟨58302289720859,140737488355328⟩
  have hre : A1563Cut34.a (3393+8192*s)=root.at s := by
    change A1563Cut34.a (3393+8192*s)=58302289720859+140737488355328*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 256 outer (root.at s) := hre ▸ slack
  let p := 160493851+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (3393+8192*s)=149845+196608*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Phase341.row73mod96P00 p) (P53Phase341.row73mod96P01 p)).mp hx
    have hp0 : Transfer (168577+221184*p) := by
      rw [show 168577+221184*p=35498672108161+85691213438976*s by unfold p; omega]
      exact paid 256 ⟨35498672108161,85691213438976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Phase341.row73mod96P02 p) (P53Phase341.row73mod96P03 p)).mp y0
    have hp1 : Transfer (38360497+50331648*p) := by
      rw [show 38360497+50331648*p=8077920053056945+19499511680335872*s by unfold p; omega]
      exact paid 256 ⟨8077920053056945,19499511680335872⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Phase341.row73mod96P04 p) (P53Phase341.row73mod96P05 p)).mp y1
    have hp2 : Transfer (61446099+80621568*p) := by
      rw [show 61446099+80621568*p=12939265983424467+31234447298506752*s by unfold p; omega]
      exact paid 256 ⟨12939265983424467,31234447298506752⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Phase341.row73mod96P06 p) (P53Phase341.row73mod96P07 p)).mp y2
    have hp3 : Transfer (1706835+2239488*p) := by
      rw [show 1706835+2239488*p=359424055095123+867623536069632*s by unfold p; omega]
      exact paid 256 ⟨359424055095123,867623536069632⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Phase341.row73mod96P08 p) (P53Phase341.row73mod96P09 p)).mp y3
    have hp4 : Transfer (19180243+25165824*p) := by
      rw [show 19180243+25165824*p=4038960026528467+9749755840167936*s by unfold p; omega]
      exact paid 256 ⟨4038960026528467,9749755840167936⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    exact (P53Three.meeting (P53Phase341.row73mod96P10 p) (P53Phase341.row73mod96P11 p)).mp y4
  · rw [show A1563Cut34.v (3393+8192*s)=560333969031163+1352605460594688*s by unfold A1563Cut34.v; omega]
    exact paid 256 ⟨560333969031163,1352605460594688⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms row73mod96
end TailCut34High341Simple
