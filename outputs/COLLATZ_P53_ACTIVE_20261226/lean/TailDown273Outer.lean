import TailSlack512
namespace TailDown273Outer
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailSlack512 (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open No1873 (j k)
open No1793 (p q)
open Post1793 (u v w)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem paid (p root : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤512*root.a) (bd : p.d≤512*root.d)
    (slack : Slack outer (root.at t)) (get : Get outer) : Transfer (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤512*root.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*root.at t+1)
    (show 1 ≤ AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [wt] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have price : newRank (p.at t)≤512*newRank (root.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans (by omega) (Nat.mul_le_mul_left 512 lo))
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep
    (TailSlack512.payDetour outer (root.at t) (p.at t) slack price)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get


theorem restoreJ (t outer : Nat) (slack : Slack outer (Down273.J t)) (get : Get outer) : Transfer (Down273.J t) := by
  let r : Prog := ⟨342289,463856467968⟩
  have hs : Slack outer (r.at t) := by simpa [r,Prog.at,Down273.J] using slack
  have pB := paid ⟨9049,12230590464⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pC := paid ⟨24057,32614907904⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  exact Down273.bridgeJ t pB pC

theorem restoreA (t outer : Nat) (slack : Slack outer (Down273.A t)) (get : Get outer) : Transfer (Down273.A t) := by
  let r : Prog := ⟨105,143327232⟩
  have hs : Slack outer (r.at t) := by simpa [r,Prog.at,Down273.A] using slack
  have pB := paid ⟨9049,12230590464⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pC := paid ⟨24057,32614907904⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  exact Down273.bridgeA t (Down273.bridgeJ t pB pC)

#print axioms restoreJ
#print axioms restoreA
end TailDown273Outer
