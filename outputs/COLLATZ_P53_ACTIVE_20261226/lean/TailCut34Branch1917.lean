import TailCut34Branch797
namespace TailCut34Branch1917
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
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
    (slack : Slack 32 outer (A1563Cut34.a (32+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (32+256*s)) := by
  let root : Prog := ⟨560749393435,4398046511104⟩
  have hre : A1563Cut34.a (32+256*s)=root.at s := by
    change A1563Cut34.a (32+256*s)=560749393435+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 32 outer (root.at s) := hre ▸ slack
  apply A1563Cut34.transport
  · let q := 148187930+1162261467*s
    rw [show A1563Cut34.u (32+256*s)=A111917Leaf.rowA q by unfold A1563Cut34.u A111917Leaf.rowA q; omega]
    have pl : Transfer (A111917Leaf.source q) := by
      rw [show A111917Leaf.source q=9711644241849+76169967501312*s by unfold A111917Leaf.source q; omega]
      exact paid 32 ⟨9711644241849,76169967501312⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    obtain ⟨x,xx,y,yy⟩ := A111917Leaf.books q
    intro hx
    have h := (converges_shift _ 10).mpr hx
    rw [x.1, ← xx.1] at h
    have g := (converges_shift _ 11).mpr (pl ((converges_shift _ 15).mp h))
    rw [yy.1, ← y.1] at g
    exact (converges_shift _ 6).mp g
  · rw [show A1563Cut34.v (32+256*s)=5389272612859+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 32 ⟨5389272612859,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch1917
