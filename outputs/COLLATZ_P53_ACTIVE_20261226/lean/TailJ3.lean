import RestorePhase49
namespace TailJ3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def J (d : Nat) := (9*d-3)/4
def leaf (a : Nat) : Prog := ⟨J a,55296⟩
def bases : List Nat := [1103, 2639, 4175, 5711, 7247, 8783, 10319, 13391, 14927, 16463, 19535, 21071, 22607, 24143]
def valid (a : Nat) : Bool := decide (Q19Exact.checkLeaf (leaf a) ∧ Q19Exact.separate (leaf a) ∧ Q19Exact.neq (leaf a) 167 ∧ Q19Exact.neq (leaf a) 1021 ∧ AvoidGate (leaf a).a (leaf a).d ∧ AutoRank.high weights522 (leaf a).a (leaf a).d=1 ∧ 0<a)
theorem all_valid : bases.all valid=true := by decide +kernel

private theorem covers : ∀ q : Fin 48, (79+512*q.val)%3=2 →
    (79+512*q.val)%8192≠1615 → (79+512*q.val)%8192≠3663 → (79+512*q.val)∈bases := by decide +kernel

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

theorem phase49 (d org : Nat) (hd : d%8192=3663) (tern : d%3=2)
    (budget : 24000*J d≤org) (get : Get org) : Transfer (J d) := by
  have h : J d%6144=2097 := by unfold J;omega
  have eq : J d=2097+6144*(J d/6144) := by omega
  rw [eq] at budget ⊢
  exact RestorePhase49.restore _ org budget get

theorem direct (d org : Nat) (hd : d%512=79) (tern : d%3=2)
    (off : d%8192≠1615) (off49 : d%8192≠3663)
    (budget : 24000*J d≤org) (get : Get org) : Transfer (J d) := by
  let a := d%24576
  have h512 : a%512=79 := by dsimp [a];rw [Nat.mod_mod_of_dvd _ (show 512∣24576 by decide)];exact hd
  have h3 : a%3=2 := by dsimp [a];rw [Nat.mod_mod_of_dvd _ (show 3∣24576 by decide)];exact tern
  have h8192 : a%8192=d%8192 := by dsimp [a];exact Nat.mod_mod_of_dvd _ (by decide)
  have ha : a<24576 := Nat.mod_lt _ (by decide)
  have rep : a=79+512*(a/512) := by omega
  have mem : a∈bases := by
    have hh := covers ⟨a/512,by omega⟩
    change (79+512*(a/512))%3=2 → (79+512*(a/512))%8192≠1615 → (79+512*(a/512))%8192≠3663 → 79+512*(a/512)∈bases at hh
    rw [←rep,h8192] at hh
    exact hh h3 off off49
  have drep : d=a+24576*(d/24576) := by dsimp [a];omega
  have eq : J d=(leaf a).at (d/24576) := by
    dsimp [J,leaf,Prog.at]
    omega
  rw [eq] at budget ⊢
  exact row a _ org (List.all_eq_true.mp all_valid a mem) budget get

theorem restore15 (d org : Nat) (hd : d%512=79) (tern : d%3=2)
    (off : d%8192≠1615) (budget : 24000*J d≤org) (get : Get org) : Transfer (J d) := by
  by_cases h : d%8192=3663
  · exact phase49 d org h tern budget get
  · exact direct d org hd tern off h budget get

#print axioms all_valid
#print axioms restore15
end TailJ3
