import Lift37Q64
namespace Offset2Expanded
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Terminal (p : Nat) : Prop :=
  (∃ q, p=2*q ∧ Lift37Q64.Guard q) ∨
  (∃ q, p=2*q+1 ∧ Offset4Macro.Guard (3*q+2))
def Guard (p : Nat) : Prop := ∃ h m, p=1+4^h*m ∧ Terminal (1+3^h*m)
theorem terminal (p : Nat) (g : Terminal p) : Converges p → Converges (3*p-2) := by
  rcases g with ⟨q,rfl,h⟩|⟨q,rfl,h⟩
  · by_cases hq : q=0
    · subst q; simp only [Nat.mul_zero,Nat.zero_sub]; exact fun a => a
    have l := shift_meet ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨2,3⟩ 0 ⟨4,6⟩ 1 (by decide +kernel) (q-1)
    dsimp [Prog.at] at l r
    simp only [Nat.zero_add,Nat.one_mul] at l
    rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=3*(2*q)-2 by omega] at r
    exact fun a => r (Lift37Q64.rule q h (l a))
  · have l := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨2,9⟩ 0 ⟨1,6⟩ 1 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 1+2*q=2*q+1 by omega,show 2+3*q=3*q+2 by omega] at l
    rw [show 2+9*q=3*(3*q+2)-4 by omega,show 1+6*q=3*(2*q+1)-2 by omega] at r
    exact fun a => r (Offset4Macro.rule _ h (l a))
theorem normalize (h m : Nat) (g : Terminal (1+3^h*m)) :
    Converges (1+4^h*m) → Converges (1+3*(4^h*m)) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := terminal (1+m) g
    rw [show 3*(1+m)-2=1+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,9⟩ 0 ⟨1,12⟩ 2 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => r (step (l a))
theorem rule (p : Nat) (g : Guard p) : Converges p → Converges (3*p-2) := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  exact normalize h m hg
#print axioms rule
end Offset2Expanded
