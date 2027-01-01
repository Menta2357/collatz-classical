import Shadow54HistoricalOne
import Shadow54Historical63
import Shadow54Historical117R1
import Shadow54Historical117R2
import Shadow54Historical117R3
namespace Shadow54HistoricalComplete
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow54HistoricalBase (Exterior BoundedExterior)
open TailEvenCleanDirect (Clean)
open P53Balance (newRank)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem all117 (n : Nat) : BoundedExterior (2^15) (CollatzResidualBase0Rank0Phase117.a n) := by
  intro pay
  have phases : n%2=0 ∨ n%4=1 ∨ n%32=3 ∨ n%32=19 ∨ n%16=7 ∨ n%16=11 ∨ n%16=15 := by omega
  rcases phases with h | h | h | h | h | h | h
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.a0 (n/2) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a0; omega] at pay ⊢
    exact Shadow54Historical117R1.bounded0 _ pay
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.rowA1 (n/4) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.rowA1; omega] at pay ⊢
    exact Shadow54Historical117R1.bounded1 _ pay
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.a3 (n/32) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a3; omega] at pay ⊢
    exact Shadow54Historical117R1.bounded3 _ pay
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.a19 (n/32) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a19; omega] at pay ⊢
    exact Shadow54Historical117R1.bounded19 _ pay
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.a7 (n/16) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a7; omega] at pay ⊢
    exact Shadow54Historical117R1.bounded7 _ pay
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.a11 (n/16) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a11; omega] at pay ⊢
    exact Shadow54Historical117R2.bounded11 _ pay
  · rw [show CollatzResidualBase0Rank0Phase117.a n=CollatzResidualBase0Rank0Phase117.a15 (n/16) by unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a15; omega] at pay ⊢
    exact Shadow54Historical117R3.bounded15 _ pay

theorem bounded (a : Nat) (r : a%54=9) : BoundedExterior (2^18) a := by
  intro pay
  have h : a=9+54*(a/54) := by omega
  let n := a/54
  have h0 : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases h0 with k|k|k
  · have eq : a=Base0Lift1Paths.a (n/3) := by unfold Base0Lift1Paths.a; dsimp [n] at k ⊢; omega
    rw [eq] at pay ⊢
    apply Shadow54HistoricalOne.bounded
    intro i cl size
    exact pay i cl (by omega)
  · have eq : a=CollatzResidualBase0Rank0Phase63.a (n/3) := by unfold CollatzResidualBase0Rank0Phase63.a; dsimp [n] at k ⊢; omega
    rw [eq] at pay ⊢
    exact Shadow54Historical63.bounded _ pay
  · have eq : a=CollatzResidualBase0Rank0Phase117.a (n/3) := by unfold CollatzResidualBase0Rank0Phase117.a; dsimp [n] at k ⊢; omega
    rw [eq] at pay ⊢
    apply all117
    intro i cl size
    exact pay i cl (by omega)

theorem failure (B outer a : Nat) (r : a%54=9) (s : Slack (B*2^54) outer a)
    (bad : ¬ Transfer a) : ∃ i, Exterior i ∧ Slack B outer i ∧ ¬Transfer i := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply bounded a r
  intro i ex size
  apply Classical.byContradiction
  intro bi
  apply no
  refine ⟨i,ex,?_,bi⟩
  have q := Nat.mul_le_mul_left (4096*B) (TailEvenBoundedFailure.price (2^18) a i size)
  rw [show B*2^54=B*(2^36*2^18) by omega] at s
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using q) s

end Shadow54HistoricalComplete
