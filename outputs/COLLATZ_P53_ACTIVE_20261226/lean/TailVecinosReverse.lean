import TailEarlyAdmitScope
namespace TailVecinosReverse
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



def root : Prog := ⟨16382,16384⟩
def second : Prog := ⟨17494,17496⟩
def end9 : Prog := ⟨19682,19683⟩
def end10 : Prog := ⟨59048,59049⟩
def end11 : Prog := ⟨177146,177147⟩
def end12 : Prog := ⟨531440,531441⟩
def end13 : Prog := ⟨1594322,1594323⟩
theorem step10 (t outer : Nat) (slack : Slack 2048 outer (root.at t)) (get : Get outer) :
    Converges (end10.at t) → Converges (end9.at t) := by
  let p : Prog := ⟨442341,442368⟩
  let q : Prog := ⟨55291,55296⟩
  have tr0 := paid 2048 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tr1 := paid 2048 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hc
  have m0 := shift_meet end10 0 (xp p) 14 (by decide +kernel) t
  have m1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have m2 := shift_meet (yp q) 11 end9 0 (by decide +kernel) t
  rw [xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hc))))
theorem step11 (t outer : Nat) (slack : Slack 2048 outer (root.at t)) (get : Get outer) :
    Converges (end11.at t) → Converges (end10.at t) := by
  let p : Prog := ⟨884709,884736⟩
  let q : Prog := ⟨110587,110592⟩
  have tr0 := paid 2048 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tr1 := paid 2048 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hc
  have m0 := shift_meet end11 0 (xp p) 15 (by decide +kernel) t
  have m1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have m2 := shift_meet (yp q) 12 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hc))))
theorem step12 (t outer : Nat) (slack : Slack 2048 outer (root.at t)) (get : Get outer) :
    Converges (end12.at t) → Converges (end11.at t) := by
  let p : Prog := ⟨1769445,1769472⟩
  let q : Prog := ⟨221179,221184⟩
  have tr0 := paid 2048 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tr1 := paid 2048 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hc
  have m0 := shift_meet end12 0 (xp p) 16 (by decide +kernel) t
  have m1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have m2 := shift_meet (yp q) 13 end11 0 (by decide +kernel) t
  rw [xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hc))))
theorem step13 (t outer : Nat) (slack : Slack 2048 outer (root.at t)) (get : Get outer) :
    Converges (end13.at t) → Converges (end12.at t) := by
  let p : Prog := ⟨3538917,3538944⟩
  let q : Prog := ⟨442363,442368⟩
  have tr0 := paid 2048 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tr1 := paid 2048 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hc
  have m0 := shift_meet end13 0 (xp p) 17 (by decide +kernel) t
  have m1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have m2 := shift_meet (yp q) 14 end12 0 (by decide +kernel) t
  rw [xp_at] at m0
  rw [yp_at,xp_at] at m1
  rw [yp_at] at m2
  exact m2 (tr1 (m1 (tr0 (m0 hc))))
theorem fromSecond (t outer : Nat) (slack : Slack 2048 outer (root.at t)) (get : Get outer)
    (last : Transfer (second.at t)) : Transfer (root.at t) := by
  intro hx
  have m0 := shift_meet (xp root) 14 end13 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c13 := m0 hx
  have c12 := step13 t outer slack get c13
  have c11 := step12 t outer slack get c12
  have c10 := step11 t outer slack get c11
  have c9 := step10 t outer slack get c10
  have m1 := shift_meet end9 0 (xp second) 3 (by decide +kernel) t
  have m2 := shift_meet (yp second) 0 (yp root) 11 (by decide +kernel) t
  rw [xp_at] at m1
  rw [yp_at,yp_at] at m2
  exact m2 (last (m1 c9))
theorem all (t outer : Nat) (slack : Slack 2048 outer (root.at t)) (get : Get outer) : Transfer (root.at t) := by
  let p : Prog := ⟨442341,442368⟩
  let q : Prog := ⟨663505,663552⟩
  let r : Prog := ⟨18873051,18874368⟩
  have tr0 := paid 2048 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) slack get
  have tr1 := paid 2048 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) slack get
  have tr2 := paid 2048 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) slack get
  intro hx
  have m0 := shift_meet (xp root) 14 end13 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c13 := m0 hx
  have c12 := step13 t outer slack get c13
  have c11 := step12 t outer slack get c12
  have c10 := step11 t outer slack get c11
  have m1 := shift_meet end10 0 (xp p) 14 (by decide +kernel) t
  have m2 := shift_meet (yp p) 13 (xp q) 12 (by decide +kernel) t
  have m3 := shift_meet (yp q) 0 (xp r) 8 (by decide +kernel) t
  have m4 := shift_meet (yp r) 21 (yp root) 14 (by decide +kernel) t
  rw [xp_at] at m1
  rw [yp_at,xp_at] at m2 m3
  rw [yp_at,yp_at] at m4
  exact m4 (tr2 (m3 (tr1 (m2 (tr0 (m1 c10))))))

theorem allHigh (i outer : Nat) (h : 16384 ∣ i+2)
    (slack : Slack 2048 outer i) (get : Get outer) : Transfer i := by
  obtain ⟨d,hd⟩ := h
  have pos : 0<d := by omega
  let t := d-1
  have eq : i=root.at t := by unfold root Prog.at t; dsimp only; omega
  rw [eq] at slack ⊢
  exact all t outer slack get

#print axioms allHigh
#print axioms fromSecond
end TailVecinosReverse
