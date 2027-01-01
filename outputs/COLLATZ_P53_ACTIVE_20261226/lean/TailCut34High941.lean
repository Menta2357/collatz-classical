import TailCut34LowRank
namespace TailCut34High941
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
    (slack : Slack 4096 outer (A1563Cut34.a (146+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (146+256*s)) := by
  let root : Prog := ⟨2519254480411,4398046511104⟩
  let u : Prog := ⟨1363471340461,2380311484416⟩
  have hre : A1563Cut34.a (146+256*s)=root.at s := by
    change A1563Cut34.a (146+256*s)=2519254480411+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 4096 outer (root.at s) := hre ▸ slack
  apply A1563Cut34.transport
  · have rank : newRank (u.at s)≤4096*newRank (root.at s) := by
      have hi := AutoRank.upper weights522 1363471340461 2380311484416 s
      rw [show AutoRank.high weights522 1363471340461 2380311484416=4962 by decide +kernel] at hi
      have hi' := Nat.mul_le_mul_right (2*(1363471340461+2380311484416*s)+1) hi
      have low := Nat.mul_le_mul_right (2*root.at s+1)
        (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
      rw [Nat.one_mul] at low
      have sb : 4962*(2*(1363471340461+2380311484416*s)+1)≤4096*(2*root.at s+1) := by
        change 4962*(2*(1363471340461+2380311484416*s)+1)≤4096*(2*(2519254480411+4398046511104*s)+1)
        omega
      unfold newRank AutoRank.rank
      exact Nat.le_trans hi' (Nat.le_trans sb (Nat.mul_le_mul_left 4096 low))
    have hu := Q19Exact.payExact (p:=u) (w:=s) (by decide +kernel) (by decide +kernel)
      (TailBudget.payDetour 4096 outer (root.at s) (u.at s) hs rank)
      ⟨Q19Exact.notPhase s (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get
    rw [show A1563Cut34.u (146+256*s)=u.at s by
      change A1563Cut34.u (146+256*s)=1363471340461+2380311484416*s
      unfold A1563Cut34.u
      omega]
    exact hu
  · rw [show A1563Cut34.v (146+256*s)=24212151336955+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 4096 ⟨24212151336955,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High941
