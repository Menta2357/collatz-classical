import TailCut34Branch205Odd
namespace TailCut34LowRank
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



def Low (i : Nat) : Prop :=
  ∃ t, i=A1563Cut34.a t ∧ AutoRank.wt weights522 (A1563Cut34.u t)=1

theorem lower (t : Nat)
    (wt : AutoRank.wt weights522 (A1563Cut34.u t)=1) :
    newRank (A1563Cut34.u t)<newRank (A1563Cut34.a t) := by
  have hb := Nat.mul_le_mul_right (2*A1563Cut34.a t+1)
    (show 1≤AutoRank.wt weights522 (A1563Cut34.a t) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at hb
  unfold newRank AutoRank.rank
  rw [wt,Nat.one_mul]
  apply Nat.lt_of_lt_of_le _ hb
  unfold A1563Cut34.a A1563Cut34.u
  omega

theorem branch (t outer : Nat)
    (slack : Slack 16 outer (A1563Cut34.a t)) (get : Get outer)
    (wt : AutoRank.wt weights522 (A1563Cut34.u t)=1)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a t) → Transfer j) :
    Transfer (A1563Cut34.a t) := by
  apply A1563Cut34.transport
  · exact ih _ (lower t wt)
  · let root : Prog := ⟨10993579547,17179869184⟩
    have hs : Slack 16 outer (root.at t) := slack
    exact paid 16 ⟨105657532411,165112971264⟩ root t outer (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

def HighResidue (t : Nat) : Prop :=
  t%256=65 ∨ t%256=246 ∨ t%256=146 ∨ t%256=73 ∨ t%256=239 ∨
  t%256=223 ∨ t%256=156 ∨ t%256=137 ∨ t%256=59

theorem lowOfOther (t : Nat) (h : ¬HighResidue t) :
    AutoRank.wt weights522 (A1563Cut34.u t)=1 := by
  let r := t%256
  let p : Prog := ⟨5949947005+9298091736*r,9298091736*256⟩
  have eq : A1563Cut34.u t=p.at (t/256) := by unfold A1563Cut34.u p Prog.at r; dsimp only; omega
  have bound : ∀ x : Fin 256, ¬HighResidue x.val →
    AutoRank.high weights522 (5949947005+9298091736*x.val) (9298091736*256)=1 := by unfold HighResidue; decide +kernel
  have hr : r<256 := Nat.mod_lt _ (by decide)
  have no : ¬HighResidue r := by
    intro hit
    apply h
    simpa only [HighResidue,r,Nat.mod_mod] using hit
  have hi := AutoRank.upper weights522 p.a p.d (t/256)
  rw [show AutoRank.high weights522 p.a p.d=1 from bound ⟨r,hr⟩ no] at hi
  rw [eq]
  exact Nat.le_antisymm hi (AutoRank.baseBound _ _)

#print axioms lower
#print axioms branch
#print axioms lowOfOther
end TailCut34LowRank
