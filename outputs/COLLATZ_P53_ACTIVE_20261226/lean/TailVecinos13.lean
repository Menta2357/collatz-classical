import TailHighVecinosScope
namespace TailVecinos13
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



def root : Prog := ⟨8190,16384⟩
def end10 : Prog := ⟨59048,118098⟩
def end11 : Prog := ⟨177146,354294⟩
def end12 : Prog := ⟨531440,1062882⟩
theorem step12 (t outer : Nat) (slack : Slack 8192 outer (root.at t)) (get : Get outer) :
    Converges (end12.at t) → Converges (end11.at t) := by
  let p : Prog := ⟨1769445,3538944⟩
  let q : Prog := ⟨221179,442368⟩
  have tr0 := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tr1 := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hc
  have m0 := shift_meet end12 0 (xp p) 16 (by decide +kernel) t
  have m1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have m2 := shift_meet (yp q) 13 end11 0 (by decide +kernel) t
  rw [xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hc))))
theorem step11 (t outer : Nat) (slack : Slack 8192 outer (root.at t)) (get : Get outer) :
    Converges (end11.at t) → Converges (end10.at t) := by
  let p : Prog := ⟨884709,1769472⟩
  let q : Prog := ⟨110587,221184⟩
  have tr0 := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tr1 := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hc
  have m0 := shift_meet end11 0 (xp p) 15 (by decide +kernel) t
  have m1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have m2 := shift_meet (yp q) 12 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hc))))
theorem all (t outer : Nat) (slack : Slack 8192 outer (root.at t)) (get : Get outer) : Transfer (root.at t) := by
  let p : Prog := ⟨294873,589824⟩
  let q : Prog := ⟨25162555,50331648⟩
  let r : Prog := ⟨497593,995328⟩
  have tr0 := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) slack get
  have tr1 := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) slack get
  have tr2 := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) slack get
  intro hx
  have m0 := shift_meet (xp root) 13 end12 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c12 := m0 hx
  have c11 := step12 t outer slack get c12
  have c10 := step11 t outer slack get c11
  have m1 := shift_meet end10 0 (xp p) 15 (by decide +kernel) t
  have m2 := shift_meet (yp p) 5 (xp q) 13 (by decide +kernel) t
  have m3 := shift_meet (yp q) 24 (xp r) 12 (by decide +kernel) t
  have m4 := shift_meet (yp r) 11 (yp root) 13 (by decide +kernel) t
  rw [xp_at] at m1
  rw [yp_at,xp_at] at m2 m3
  rw [yp_at,yp_at] at m4
  exact m4 (tr2 (m3 (tr1 (m2 (tr0 (m1 c10))))))

theorem exact13 (i outer : Nat) (h : i+2=8192*(1+2*((i+2)/16384)))
    (slack : Slack 8192 outer i) (get : Get outer) : Transfer i := by
  let t := (i+2)/16384
  have eq : i=root.at t := by unfold root Prog.at t; dsimp only; omega
  rw [eq] at slack ⊢
  exact all t outer slack get
#print axioms exact13
end TailVecinos13
