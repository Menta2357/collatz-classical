import Tail1431Scope
namespace Tail1917Partial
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



private theorem cheaper (p root : Prog) (t : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1) (ba : p.a<root.a) (bd : p.d≤root.d) : newRank (p.at t)<newRank (root.at t) := by
  have hi := AutoRank.upper weights522 p.a p.d t
  rw [wt] at hi
  have hi' := Nat.mul_le_mul_right (2*p.at t+1) hi
  rw [Nat.one_mul] at hi'
  have lo := Nat.mul_le_mul_right (2*root.at t+1) (show 1≤AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have sb : p.at t<root.at t := Nat.add_lt_add_of_lt_of_le ba (Nat.mul_le_mul_right t bd)
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le (by omega) lo)
theorem oddBranch (q : Nat)
    (ih : ∀ j, newRank j<newRank (A7971917.rowA (1+2*q)) → Transfer j) : Transfer (A7971917.rowA (1+2*q)) := by
  let root : Prog := ⟨3965,4096⟩
  let p : Prog := ⟨3764,3888⟩
  have eq : A7971917.rowA (1+2*q)=root.at q := by unfold A7971917.rowA root Prog.at; dsimp only; omega
  rw [eq] at ih ⊢
  have tr := ih (p.at q) (cheaper p root q (by decide +kernel) (by decide) (by decide))
  intro hx
  have m0 := shift_meet (xp root) 10 (xp p) 2 (by decide +kernel) q
  have m1 := shift_meet (yp p) 4 (yp root) 12 (by decide +kernel) q
  rw [xp_at,xp_at] at m0
  rw [yp_at,yp_at] at m1
  exact m1 (tr (m0 hx))
theorem directBranch (q : Nat) : Transfer (A7971917.rowA (2+4*q)) := by
  let root : Prog := ⟨6013,8192⟩
  have eq : A7971917.rowA (2+4*q)=root.at q := by unfold A7971917.rowA root Prog.at; dsimp only; omega
  rw [eq]
  have m := shift_meet (xp root) 13 (yp root) 13 (by decide +kernel) q
  rw [xp_at,yp_at] at m
  exact m
theorem sourceRoute (q : Nat) (tr : Transfer (A7971917.source q)) : Transfer (A7971917.rowA q) := by
  let root : Prog := ⟨1917,2048⟩
  let p : Prog := ⟨61369,65536⟩
  intro hx
  have m0 := shift_meet (xp root) 10 (xp p) 15 (by decide +kernel) q
  have m1 := shift_meet (yp p) 11 (yp root) 6 (by decide +kernel) q
  rw [xp_at,xp_at] at m0
  rw [yp_at,yp_at] at m1
  exact m1 (tr (m0 hx))
theorem safe0 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (3*q))) (get : Get outer) :
    Transfer (A7971917.rowA (3*q)) := by
  let root : Prog := ⟨1917,6144⟩
  let p : Prog := ⟨61369,196608⟩
  apply sourceRoute
  have sp : A7971917.source (3*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (3*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
#print axioms oddBranch
#print axioms directBranch
#print axioms safe0
end Tail1917Partial
