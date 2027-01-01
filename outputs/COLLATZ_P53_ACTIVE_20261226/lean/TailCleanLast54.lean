import TailClean103
import TailRestoreA58Slack
namespace TailCleanLast54
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (Clean BoundedClean)
open TailBudget (Slack)
open Rest28Triple (Get)
open VecinosResiduals
open P53Balance (newRank)
set_option maxHeartbeats 1500000
abbrev Prior := CollatzResidualBase0Rank0A11Favorable.PriorAdmitted
theorem exactWall (i : Nat) (cl : Clean i) (bad : ¬Transfer i)
    (prior : ¬Prior i) :
    i%128=103 ∨ i%54=9 ∨ Base0Corte58Q12.Removed58 i := by
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  obtain ⟨n103,n54,n58⟩ := no
  unfold Clean at cl
  obtain ⟨odd,h3,h8192,h15,h45⟩ := cl
  have E : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      exact h3 (by omega)
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      exact h8192 (by omega)
    · exact fun g => bad (P53Flex.neighborTransfer g)
  have direct : ¬Base0Direct27.Direct i := fun h => bad (Base0Direct27.transfer i h)
  exact prior (A7971387.priorNo54 i odd E h15 direct h45 n103 n54 n58)
theorem reduce (B outer i : Nat) (hb : 739≤B) (get : Get outer)
    (cl : Clean i) (s : Slack (B*2^36) outer i) (bad : ¬Transfer i) :
    ∃ k, Clean k ∧ Slack B outer k ∧ ¬Transfer k ∧ (Prior k ∨ k%54=9) := by
  have s' : Slack B outer i := by
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank i) (by omega)) s
  by_cases pr : Prior i
  · exact ⟨i,cl,s',bad,Or.inl pr⟩
  rcases exactWall i cl bad pr with w103 | w54 | w58
  · exact TailClean103.reducePrior B outer i w103 cl s bad
  · exact ⟨i,cl,s',bad,Or.inr w54⟩
  · obtain ⟨t,_,eq⟩ := w58
    rw [eq] at s' bad
    exact (bad (TailRestoreA58Slack.restoreSlack B t outer hb s' get)).elim
theorem fromEven (B C outer a : Nat) (hb : 739≤B) (get : Get outer)
    (s : Slack ((B*2^36)*(2^36*C)) outer a)
    (rule : BoundedClean C a) (bad : ¬Transfer a) :
    ∃ k, Clean k ∧ Slack B outer k ∧ ¬Transfer k ∧ (Prior k ∨ k%54=9) := by
  obtain ⟨i,cl,sl,b⟩ := TailEvenCleanDirect.failure (B*2^36) C outer a s rule bad
  exact reduce B outer i hb get cl sl b
#print axioms exactWall
#print axioms reduce
#print axioms fromEven
end TailCleanLast54
