import TailJ3
import RestoreA58
import Q19ExactNo58
namespace TailJ3Full
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
open TailJ3 (J leaf)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def p : Prog := leaf 17999
theorem cert : Q19ExactNo58.checkLeaf p ∧ Q19ExactNo58.separate p ∧ Q19ExactNo58.neq p 167 ∧ Q19ExactNo58.neq p 1021 ∧ AvoidGate p.a p.d ∧ AutoRank.high weights522 p.a p.d=1 := by decide +kernel
theorem row (t org : Nat) (budget : 24000*p.at t≤org) (get : Get org) : Transfer (p.at t) := by
  by_cases hit : Base0Corte58Q12.Removed58 (p.at t)
  · obtain ⟨s,_,eq⟩ := hit
    rw [eq] at budget ⊢
    exact RestoreA58.restore s org (by omega) get
  obtain ⟨ck,sep,o167,o1021,g,w⟩ := cert
  have small : 4096*(2*p.at t+1)<729*(2*org+1) := by dsimp [p,leaf,J,Prog.at] at *; omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have down : NewDown org (p.at t) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))
  exact Q19ExactNo58.payExact (p:=p) (w:=t) ck sep hit down
    ⟨Q19ExactNo58.notPhase t o167,Q19ExactNo58.notPhase t o1021⟩ g get
theorem restore (d org : Nat) (hd : d%512=79) (tern : d%3=2)
    (budget : 24000*J d≤org) (get : Get org) : Transfer (J d) := by
  by_cases h : d%8192=1615
  · have rem : d%24576=17999 := by omega
    have rr : d=17999+24576*(d/24576) := by omega
    have eq : J d=p.at (d/24576) := by dsimp [J,p,leaf,Prog.at];omega
    rw [eq] at budget ⊢
    exact row _ org budget get
  · exact TailJ3.restore15 d org hd tern h budget get
#print axioms cert
#print axioms restore
end TailJ3Full
