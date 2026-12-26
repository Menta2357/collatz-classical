import Tail1917Partial
namespace Tail1917Safe2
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



theorem r2 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (2+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (2+27*q)) := by
  let root : Prog := ⟨6013,55296⟩
  let p : Prog := ⟨192441,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (2+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (2+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r5 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (5+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (5+27*q)) := by
  let root : Prog := ⟨12157,55296⟩
  let p : Prog := ⟨389049,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (5+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (5+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r8 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (8+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (8+27*q)) := by
  let root : Prog := ⟨18301,55296⟩
  let p : Prog := ⟨585657,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (8+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (8+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r11 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (11+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (11+27*q)) := by
  let root : Prog := ⟨24445,55296⟩
  let p : Prog := ⟨782265,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (11+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (11+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r14 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (14+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (14+27*q)) := by
  let root : Prog := ⟨30589,55296⟩
  let p : Prog := ⟨978873,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (14+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (14+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r20 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (20+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (20+27*q)) := by
  let root : Prog := ⟨42877,55296⟩
  let p : Prog := ⟨1372089,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (20+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (20+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r23 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (23+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (23+27*q)) := by
  let root : Prog := ⟨49021,55296⟩
  let p : Prog := ⟨1568697,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (23+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (23+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r26 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (26+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (26+27*q)) := by
  let root : Prog := ⟨55165,55296⟩
  let p : Prog := ⟨1765305,1769472⟩
  apply Tail1917Partial.sourceRoute
  have sp : A7971917.source (26+27*q)=p.at q := by unfold A7971917.source p Prog.at; dsimp only; omega
  rw [sp]
  exact paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by
      have eq : root.at q=A7971917.rowA (26+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
      rw [eq]
      exact slack) get
theorem r17 (q outer : Nat) (slack : Slack 33 outer (A7971917.rowA (17+27*q))) (get : Get outer) :
    Transfer (A7971917.rowA (17+27*q)) := by
  let root : Prog := ⟨36733,55296⟩
  let p : Prog := ⟨195913,294912⟩
  have eq : root.at q=A7971917.rowA (17+27*q) := by unfold root Prog.at A7971917.rowA; dsimp only; omega
  have tr := paid 33 p root q outer (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by rw [eq]; exact slack) get
  rw [←eq]
  intro hx
  have m0 := shift_meet (xp root) 3 (xp p) 7 (by decide +kernel) q
  have m1 := shift_meet (yp p) 11 (yp root) 7 (by decide +kernel) q
  rw [xp_at,xp_at] at m0
  rw [yp_at,yp_at] at m1
  exact m1 (tr (m0 hx))
theorem all (q outer : Nat) (h : q%3=2)
    (slack : Slack 33 outer (A7971917.rowA q)) (get : Get outer) : Transfer (A7971917.rowA q) := by
  have hr : q%27=2 ∨ q%27=5 ∨ q%27=8 ∨ q%27=11 ∨ q%27=14 ∨ q%27=17 ∨ q%27=20 ∨ q%27=23 ∨ q%27=26 := by omega
  rcases hr with h2|h5|h8|h11|h14|h17|h20|h23|h26
  · have eq : q=2+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r2 _ _ slack get
  · have eq : q=5+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r5 _ _ slack get
  · have eq : q=8+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r8 _ _ slack get
  · have eq : q=11+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r11 _ _ slack get
  · have eq : q=14+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r14 _ _ slack get
  · have eq : q=17+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r17 _ _ slack get
  · have eq : q=20+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r20 _ _ slack get
  · have eq : q=23+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r23 _ _ slack get
  · have eq : q=26+27*(q/27) := by omega
    rw [eq] at slack ⊢
    exact r26 _ _ slack get
#print axioms all
end Tail1917Safe2
