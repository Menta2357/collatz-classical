import EvenOffsetMacro
namespace Lift37Q64
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def PlusGuard (p : Nat) : Prop :=
  ForwardQ64.Before37 p ∨ ∃ k, p=4*k+2 ∧ EvenOffsetMacro.Guard (3*k+2)
theorem plus (p : Nat) (g : PlusGuard p) : Converges p → Converges (3*p-1) := by
  rcases g with h|⟨k,rfl,h⟩
  · exact ForwardQ64.before37 _ h
  · have l := shift_meet ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) k
    have r := shift_meet ⟨4,9⟩ 0 ⟨5,12⟩ 2 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 2+4*k=4*k+2 by omega,show 2+3*k=3*k+2 by omega] at l
    rw [show 4+9*k=3*(3*k+2)-2 by omega,show 5+12*k=3*(4*k+2)-1 by omega] at r
    exact fun a => r (EvenOffsetMacro.rule _ h (l a))
def Guard (p : Nat) : Prop := ∃ h m : Nat, p=1+4^h*m ∧ PlusGuard (1+3^h*m)
theorem normalize (h m : Nat) (g : PlusGuard (1+3^h*m)) :
    Converges (1+4^h*m) → Converges (2+3*(4^h*m)) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := plus (1+m) g
    rw [show 3*(1+m)-1=2+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨2,9⟩ 0 ⟨2,12⟩ 2 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => r (step (l a))
theorem rule (p : Nat) (g : Guard p) : Converges p → Converges (3*p-1) := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-1=2+3*(4^h*m) by omega]
  exact normalize h m hg
end Lift37Q64

namespace Offset4Macro
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Guard (p : Nat) : Prop :=
  (∃ q, p=2*q ∧ EvenOffsetMacro.Guard q) ∨
  (∃ a, p=16*a+3 ∧ ForwardQ64.AdjGuard (9*a+1))
theorem rule (p : Nat) (g : Guard p) : Converges p → Converges (3*p-4) := by
  rcases g with ⟨q,rfl,h⟩|⟨a,rfl,h⟩
  · by_cases hq : q=0
    · subst q
      simp only [Nat.mul_zero, Nat.zero_sub]
      exact fun a => a
    have l := shift_meet ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨1,3⟩ 0 ⟨2,6⟩ 1 (by decide +kernel) (q-1)
    dsimp [Prog.at] at l r
    simp only [Nat.zero_add,Nat.one_mul] at l
    rw [show 1+3*(q-1)=3*q-2 by omega,show 2+6*(q-1)=3*(2*q)-4 by omega] at r
    exact fun a => r (EvenOffsetMacro.rule q h (l a))
  · have l := shift_meet ⟨3,16⟩ 4 ⟨2,9⟩ 0 (by decide +kernel) a
    have r := shift_meet ⟨1,9⟩ 0 ⟨5,48⟩ 4 (by decide +kernel) a
    dsimp [Prog.at] at l r
    rw [show 3+16*a=16*a+3 by omega,show 2+9*a=9*a+1+1 by omega] at l
    rw [show 1+9*a=9*a+1 by omega,show 5+48*a=3*(16*a+3)-4 by omega] at r
    exact fun c => r (ForwardQ64.adjacent (9*a+1) h (l c))
end Offset4Macro
#print axioms Lift37Q64.rule
#print axioms Offset4Macro.rule
