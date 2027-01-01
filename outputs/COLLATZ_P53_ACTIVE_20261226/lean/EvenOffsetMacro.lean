import ForwardQ64
namespace EvenOffsetMacro
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Guard (u : Nat) : Prop :=
  ∃ h m q : Nat, u=1+4^h*m ∧ 1+3^h*m=2*q ∧ ForwardQ64.Before37 q
theorem normalize (h m q : Nat) (eq : 1+3^h*m=2*q) (g : ForwardQ64.Before37 q) :
    Converges (1+4^h*m) → Converges (1+3*(4^h*m)) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq ⊢
    have l := shift_meet ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) q
    dsimp [Prog.at] at l
    simp only [Nat.zero_add,Nat.one_mul] at l
    have hp : q>0 := by omega
    rw [show 2*q=1+m by omega] at l
    -- use direct even high arm 6q−2; represented with q−1, constant4.
    have r' := shift_meet ⟨2,3⟩ 0 ⟨4,6⟩ 1 (by decide +kernel) (q-1)
    -- output F(4+6(q−1))=2+3(q−1)=3q−1
    dsimp [Prog.at] at r'
    rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=1+3*m by omega] at r'
    exact fun a => r' (ForwardQ64.before37 q g (l a))
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ⊢
    have step := ih (3*m) eq 
    have l := shift_meet ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,9⟩ 0 ⟨1,12⟩ 2 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => r (step (l a))
theorem rule (u : Nat) (g : Guard u) : Converges u → Converges (3*u-2) := by
  obtain ⟨h,m,q,rfl,e,g⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  exact normalize h m q e g
#print axioms normalize
#print axioms rule
end EvenOffsetMacro
