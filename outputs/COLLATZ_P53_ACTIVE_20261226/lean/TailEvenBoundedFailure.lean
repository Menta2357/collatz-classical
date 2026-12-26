import TailEvenBoundedDirect
namespace TailEvenBoundedFailure
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
def BoundedOdd (C a : Nat) : Prop :=
  (∀ i, i%2=1 → 2*i+1≤C*(2*a+1) → Transfer i) → Transfer a
theorem price (C a i : Nat) (bound : 2*i+1≤C*(2*a+1)) :
    newRank i≤(2^36*C)*newRank a := by
  have wu := Nat.mul_le_mul_right (2*i+1) (TailTerminalSpike3222Rank.weightBound36 i)
  have wl := Nat.mul_le_mul_right (2*a+1)
    (AutoRank.baseBound (fun g => decide (a%g.m=g.r)) weights522)
  rw [Nat.one_mul] at wl
  unfold newRank AutoRank.rank
  calc
    AutoRank.wt weights522 i*(2*i+1) ≤ 2^36*(2*i+1) := wu
    _ ≤ 2^36*(C*(2*a+1)) := Nat.mul_le_mul_left _ bound
    _ = (2^36*C)*(2*a+1) := by ac_rfl
    _ ≤ (2^36*C)*(AutoRank.wt weights522 a*(2*a+1)) := Nat.mul_le_mul_left _ wl

theorem failure (B C outer a : Nat)
    (s : Slack (B*(2^36*C)) outer a) (rule : BoundedOdd C a)
    (bad : ¬Transfer a) : ∃ i, i%2=1 ∧ Slack B outer i ∧ ¬Transfer i := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply rule
  intro i odd bound
  apply Classical.byContradiction
  intro bi
  apply no
  refine ⟨i,odd,?_,bi⟩
  have q := Nat.mul_le_mul_left (4096*B) (price C a i bound)
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using q) s

def Rows (a : Nat) : Prop :=
  a%96=12 ∨ a%96=24 ∨ a%96=40 ∨ a%96=52 ∨
  a%96=76 ∨ a%96=84 ∨ a%96=88 ∨ a%96=72

theorem bounded (a : Nat) (row : Rows a) : BoundedOdd 14285965 a := by
  unfold Rows at row
  rcases row with p|p|p|p|p|p|p|p
  · rw [show a=12+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer12_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=24+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer24_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=40+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer40_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=52+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer52_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=76+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer76_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=84+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer84_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=88+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer88_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · rw [show a=72+96*(a/96) by omega]
    intro pay
    apply TailEvenBoundedDirect.transfer72_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
theorem directFailure (B outer a : Nat) (row : Rows a)
    (s : Slack (B*(2^36*14285965)) outer a) (bad : ¬Transfer a) :
    ∃ i, i%2=1 ∧ Slack B outer i ∧ ¬Transfer i :=
  failure B 14285965 outer a s (bounded a row) bad
#print axioms price
#print axioms failure
#print axioms bounded
#print axioms directFailure
end TailEvenBoundedFailure
