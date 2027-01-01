import TailVecinos6D1Lift
namespace TailVecinos7Uniform
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open PortNightSeparation (oldRows)
open GapSeven205Compose (masks)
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




theorem uniform (t outer : Nat) (slack : Slack 1048576 outer ((⟨126,256⟩ : Prog).at t)) (get : Get outer) (tp0 : Transfer ((⟨8165,16384⟩ : Prog).at t)) (tp1 : Transfer ((⟨1019,2048⟩ : Prog).at t)) (tp2 : Transfer ((⟨4057,8192⟩ : Prog).at t)) : Transfer ((⟨126,256⟩ : Prog).at t) := by
  let root : Prog := ⟨126,256⟩
  let p0 : Prog := ⟨8165,16384⟩
  let p1 : Prog := ⟨1019,2048⟩
  let p2 : Prog := ⟨4057,8192⟩
  let p3 : Prog := ⟨18259,36864⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms uniform

theorem d5 (t outer : Nat) (slack : Slack 1048576 outer ((⟨638,2304⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨638,2304⟩ : Prog).at t) := by
  let root : Prog := ⟨638,2304⟩
  let p0 : Prog := ⟨40933,147456⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨5115,18432⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨91987,331776⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let a : Prog := ⟨13627,49152⟩
  have ta := paid 1048576 a root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let b : Prog := ⟨17247,62208⟩
  have tb := paid 1048576 b root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp a) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp a) 6 (xp b) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp b) 0 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m4
  have m5 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m5
  intro hx
  exact m5 (tp3 (m4 (tb (m3 (ta (m2 (tp1 (m1 (tp0 (m0 hx))))))))))
#print axioms d5
end TailVecinos7Uniform
