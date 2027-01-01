import TailVecinos7D9D15
namespace TailVecinos7ReverseDirect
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




theorem d1 (t outer : Nat) (slack : Slack 1048576 outer ((⟨126,1536⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨126,1536⟩ : Prog).at t) := by
  let root : Prog := ⟨126,1536⟩
  let high : Prog := ⟨728,8748⟩
  let low : Prog := ⟨242,2916⟩
  let a : Prog := ⟨4057,49152⟩
  have ta := paid 1048576 a root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let b : Prog := ⟨36519,442368⟩
  have tb := paid 1048576 b root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let c : Prog := ⟨18259,221184⟩
  have tc := paid 1048576 c root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 7 high 0 (by decide +kernel) t
  rw [xp_at] at m0
  have m1 := shift_meet high 2 low 2 (by decide +kernel) t
  have m2 := shift_meet low 0 (xp a) 12 (by decide +kernel) t
  rw [xp_at] at m2
  have m3 := shift_meet (yp a) 0 (xp b) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp b) 11 (xp c) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m4
  have m5 := shift_meet (yp c) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m5
  intro hx
  exact m5 (tc (m4 (tb (m3 (ta (m2 (m1 (m0 hx))))))))
#print axioms d1

theorem d17 (t outer : Nat) (slack : Slack 1048576 outer ((⟨2174,4608⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨2174,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨2174,4608⟩
  let high : Prog := ⟨12392,26244⟩
  let low : Prog := ⟨4130,8748⟩
  let a : Prog := ⟨23197,49152⟩
  have ta := paid 1048576 a root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let b : Prog := ⟨17815989,37748736⟩
  have tb := paid 1048576 b root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let c : Prog := ⟨95018611,201326592⟩
  have tc := paid 1048576 c root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 7 high 0 (by decide +kernel) t
  rw [xp_at] at m0
  have m1 := shift_meet high 2 low 2 (by decide +kernel) t
  have m2 := shift_meet low 0 (xp a) 12 (by decide +kernel) t
  rw [xp_at] at m2
  have m3 := shift_meet (yp a) 8 (xp b) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp b) 0 (xp c) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m4
  have m5 := shift_meet (yp c) 24 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m5
  intro hx
  exact m5 (tc (m4 (tb (m3 (ta (m2 (m1 (m0 hx))))))))
#print axioms d17
end TailVecinos7ReverseDirect
