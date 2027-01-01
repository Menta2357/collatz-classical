import Restore1855
import Q19ExactNo1855
namespace TailJ5
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def J (d : Nat) := (81*d-3)/4
def leaf (a : Nat) : Prog := ⟨J a,497664⟩
def bases : List Nat := [2639, 4175, 5711, 7247, 8783, 10319, 11855, 13391, 14927, 16463, 17999, 19535, 21071, 22607, 24143]
def valid (a : Nat) : Bool := decide (Q19Exact.checkLeaf (leaf a) ∧ Q19Exact.separate (leaf a) ∧ Q19Exact.neq (leaf a) 167 ∧ Q19Exact.neq (leaf a) 1021 ∧ AvoidGate (leaf a).a (leaf a).d ∧ AutoRank.high weights522 (leaf a).a (leaf a).d=1 ∧ 0<a)
theorem all_valid : bases.all valid=true := by decide +kernel

private theorem covers : ∀ q : Fin 48, (79+512*q.val)%3=2 →
    (79+512*q.val)%8192≠1103 → (79+512*q.val)∈bases := by decide +kernel

private theorem row (a t org : Nat) (ok : valid a=true)
    (budget : 24000*(leaf a).at t≤org) (get : Get org) : Transfer ((leaf a).at t) := by
  have h : Q19Exact.checkLeaf (leaf a) ∧ Q19Exact.separate (leaf a) ∧ Q19Exact.neq (leaf a) 167 ∧ Q19Exact.neq (leaf a) 1021 ∧ AvoidGate (leaf a).a (leaf a).d ∧ AutoRank.high weights522 (leaf a).a (leaf a).d=1 ∧ 0<a := of_decide_eq_true ok
  obtain ⟨ck,sep,o167,o1021,g,w,pos⟩ := h
  have ppos : 0<(leaf a).at t := by dsimp [leaf,J,Prog.at];omega
  have small : 4096*(2*(leaf a).at t+1)<729*(2*org+1) := by omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 (leaf a).a (leaf a).d t
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*(leaf a).at t+1) bd
  rw [Nat.one_mul] at lo hi
  have down : NewDown org ((leaf a).at t) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))
  exact Q19Exact.payExact (p:=leaf a) (w:=t) ck sep down
    ⟨Q19Exact.notPhase t o167,Q19Exact.notPhase t o1021⟩ g get

theorem direct (d org : Nat) (hd : d%512=79) (tern : d%3=2)
    (off : d%8192≠1103)
    (budget : 24000*J d≤org) (get : Get org) : Transfer (J d) := by
  let a := d%24576
  have h512 : a%512=79 := by dsimp [a];rw [Nat.mod_mod_of_dvd _ (show 512∣24576 by decide)];exact hd
  have h3 : a%3=2 := by dsimp [a];rw [Nat.mod_mod_of_dvd _ (show 3∣24576 by decide)];exact tern
  have h8192 : a%8192=d%8192 := by dsimp [a];exact Nat.mod_mod_of_dvd _ (by decide)
  have ha : a<24576 := Nat.mod_lt _ (by decide)
  have rep : a=79+512*(a/512) := by omega
  have mem : a∈bases := by
    have hh := covers ⟨a/512,by omega⟩
    change (79+512*(a/512))%3=2 → (79+512*(a/512))%8192≠1103 → 79+512*(a/512)∈bases at hh
    rw [←rep,h8192] at hh
    exact hh h3 off
  have drep : d=a+24576*(d/24576) := by dsimp [a];omega
  have eq : J d=(leaf a).at (d/24576) := by
    dsimp [J,leaf,Prog.at]
    omega
  rw [eq] at budget ⊢
  exact row a _ org (List.all_eq_true.mp all_valid a mem) budget get


def v : Prog := leaf 1103
theorem cert : Q19ExactNo1855.checkLeaf v ∧ Q19ExactNo1855.separate v ∧ Q19ExactNo1855.neq v 167 ∧ Q19ExactNo1855.neq v 1021 ∧ AvoidGate v.a v.d ∧ AutoRank.high weights522 v.a v.d=1 := by decide +kernel
theorem exception (t org : Nat) (budget : 24000*v.at t≤org) (get : Get org) : Transfer (v.at t) := by
  by_cases hit : No1855.Cut (v.at t)
  · obtain ⟨s,eq⟩ := hit
    rw [eq] at budget ⊢
    exact Restore1855.restore s org budget get
  obtain ⟨ck,sep,o167,o1021,g,w⟩ := cert
  have small : 4096*(2*v.at t+1)<729*(2*org+1) := by dsimp [v,leaf,J,Prog.at] at *; omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 v.a v.d t
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*v.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have down : NewDown org (v.at t) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))
  exact Q19ExactNo1855.payExact (p:=v) (w:=t) ck sep hit down
    ⟨Q19ExactNo1855.notPhase t o167,Q19ExactNo1855.notPhase t o1021⟩ g get
theorem restore (d org : Nat) (hd : d%512=79) (tern : d%3=2)
    (budget : 24000*J d≤org) (get : Get org) : Transfer (J d) := by
  by_cases h : d%8192=1103
  · have rem : d%24576=1103 := by omega
    have rr : d=1103+24576*(d/24576) := by omega
    have eq : J d=v.at (d/24576) := by dsimp [J,v,leaf,Prog.at];omega
    rw [eq] at budget ⊢
    exact exception _ org budget get
  · exact direct d org hd tern h budget get
#print axioms cert
#print axioms restore
end TailJ5
