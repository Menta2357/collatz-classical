import TailVecinos7D3
namespace TailVecinos6D1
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




theorem branch (t outer : Nat) (slack : Slack 1048576 outer ((⟨62,1152⟩ : Prog).at t)) (get : Get outer) (tp2 : Transfer ((⟨334,6144⟩ : Prog).at t)) : Transfer ((⟨62,1152⟩ : Prog).at t) := by
  let root : Prog := ⟨62,1152⟩
  let p0 : Prog := ⟨15,288⟩
  let p1 : Prog := ⟨10771,196608⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨334,6144⟩
  let p3 : Prog := ⟨2259,41472⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q0 : Prog := ⟨1345,24576⟩
  have tq0 := paid 1048576 q0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q1 : Prog := ⟨2756167,50331648⟩
  have tq1 := paid 1048576 q1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q2 : Prog := ⟨3027,55296⟩
  have tq2 := paid 1048576 q2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have i0 := shift_meet (xp p0) 1 (xp q0) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at i0
  have i1 := shift_meet (yp q0) 12 (xp q1) 23 (by decide +kernel) t
  rw [yp_at,xp_at] at i1
  have i2 := shift_meet (yp q1) 18 (xp q2) 5 (by decide +kernel) t
  rw [yp_at,xp_at] at i2
  have i3 := shift_meet (yp q2) 9 (yp p0) 3 (by decide +kernel) t
  rw [yp_at,yp_at] at i3
  have tp0 : Transfer (p0.at t) := fun hx => i3 (tq2 (i2 (tq1 (i1 (tq0 (i0 hx))))))
  have m0 := shift_meet (xp root) 2 (xp p0) 0 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 4 (xp p1) 15 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 15 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 2 (xp p3) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 9 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))

#print axioms branch
end TailVecinos6D1
