import TailVecinos7ReverseDirect
import GapSixSecondZ
namespace TailVecinos7Reverse141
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




open TerrasClock (orbit)
def root : Prog := ⟨89982,393216⟩
def high : Prog := ⟨512486,2239488⟩
def low : Prog := ⟨170828,746496⟩
def S : Prog := ⟨40540,177147⟩
def Z : Prog := ⟨364850,1594323⟩
def a : Prog := ⟨2879449,12582912⟩
def b : Prog := ⟨25915047,113246208⟩
def c : Prog := ⟨12957523,56623104⟩
theorem branch (v outer : Nat) (slack : Slack 1048576 outer (root.at v)) (get : Get outer)
    (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have ta := paid 1048576 a root v outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tb := paid 1048576 b root v outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have tc := paid 1048576 c root v outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 7 high 0 (by decide +kernel) v
  have m1 := shift_meet high 10 Z 0 (by decide +kernel) v
  have m2 := shift_meet S 0 low 10 (by decide +kernel) v
  have m3 := shift_meet low 0 (xp a) 12 (by decide +kernel) v
  have m4 := shift_meet (yp a) 0 (xp b) 0 (by decide +kernel) v
  have m5 := shift_meet (yp b) 11 (xp c) 10 (by decide +kernel) v
  have m6 := shift_meet (yp c) 11 (yp root) 7 (by decide +kernel) v
  simp only [xp_at,yp_at] at m0 m3 m4 m5 m6
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez] at m1
  obtain ⟨k,hk⟩ := hit
  intro hx
  have h := (converges_shift (9*S.at v-10) k).mpr (m1 (m0 hx))
  rw [hk] at h
  have cs := (converges_shift (S.at v) k).mp h
  exact m6 (tc (m5 (tb (m4 (ta (m3 (m2 cs)))))))

theorem family (h : Nat) : ∃ v, v<2^(2*h+8) ∧ ∀ u outer,
    Slack 1048576 outer (root.at (v+2^(2*h+8)*u)) → Get outer →
    Transfer (root.at (v+2^(2*h+8)*u)) := by
  obtain ⟨w,hw,_,rule⟩ := GapSixSecondZ.terminal h
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine 40540 177147 w (2*h+8) (by decide)
  refine ⟨v,hv,?_⟩
  intro u outer slack get
  let Vv := v+2^(2*h+8)*u
  have residue : (S.at Vv)%2^(2*h+8)=w := by
    dsimp [S,Prog.at,Vv]
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 177147*(2^(2*h+8)*u)=(177147*u)*2^(2*h+8) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt hw)
  exact branch Vv outer slack get (rule (S.at Vv) residue)
#print axioms branch
#print axioms family
end TailVecinos7Reverse141
