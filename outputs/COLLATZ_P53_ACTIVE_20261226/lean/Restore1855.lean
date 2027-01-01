import RestoreA58
import Joint1001
namespace Restore1855
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def A : Prog := ⟨22335,5015306502144⟩
private theorem price (p : Prog) (s org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤5*A.a) (bd : p.d≤5*A.d)
    (budget : 24000*A.at s≤org) : NewDown org (p.at s) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right s bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at s≤5*A.at s := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have pos : 0<A.at s := Nat.lt_of_lt_of_le (by decide : 0<A.a) (Nat.le_add_right _ _)
  have small : 4096*(2*p.at s+1)<729*(2*org+1) := by omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d s
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*p.at s+1) bd
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))


private theorem paid (p : Prog) (s org : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤5*A.a) (bd : p.d≤5*A.d)
    (budget : 24000*A.at s≤org) (get : Get org) : Transfer (p.at s) :=
  Q19Exact.payExact (p:=p) (w:=s) ok sep
    (price _ s org wt ba bd budget)
    ⟨Q19Exact.notPhase s no167,Q19Exact.notPhase s no1021⟩ gate get


theorem restore (s org : Nat) (budget : 24000*No1793.q s≤org) (get : Get org) :
    Transfer (No1793.q s) := by
  have hb : 24000*A.at s≤org := by simpa [A,Prog.at,No1793.q] using budget
  apply No1855.route
  · apply Joint1001.route_u
    exact paid ⟨41829,9393093476352⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
  · apply Joint1001.route_v
    · exact paid ⟨33501,7522959753216⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
    · exact paid ⟨66075,14843406974976⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
    · exact paid ⟨47061,10567230160896⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
    · exact paid ⟨89343,20061226008576⟩ s org (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb get
#print axioms restore
end Restore1855
