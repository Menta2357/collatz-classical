import J22Rest28Phase33Q64
namespace ReverseAdaptiveQ64
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Terminal (z : Nat) : Prop :=
  z%4=3 ∨ ∃ a : Nat, z=4*a+1 ∧ ReverseQ64.GoodQ a
def Guard (u : Nat) : Prop := ∃ h m : Nat, u+1=2^h*m ∧ Terminal (3^h*m)
theorem adaptive (h u m : Nat) (eq : u+1=2^h*m) (ok : Terminal (3^h*m)) :
    Converges (3*u+2) → Converges u := by
  induction h generalizing u m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq ok
    rcases ok with a|⟨a,e,g⟩
    · have z := shift_meet ⟨8,12⟩ 2 ⟨2,4⟩ 2 (by decide +kernel) (u/4)
      dsimp [Prog.at] at z
      rwa [show 8+12*(u/4)=3*u+2 by omega, show 2+4*(u/4)=u by omega] at z
    · have l := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) a
      have r := shift_meet ⟨0,1⟩ 0 ⟨0,4⟩ 2 (by decide +kernel) a
      dsimp [Prog.at] at l r
      rw [show 2+12*a=3*u+2 by omega] at l
      rw [show 0+4*a=u by omega] at r
      rw [show 2+9*a=9*a+2 by omega] at l
      simp only [Nat.zero_add,Nat.one_mul] at r
      exact fun hu => r (ReverseQ64.bridge a g (l hu))
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ok
    rw [show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at eq
    have step := ih (3*(u/2)+2) (3*m) (by
      rw [show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
      omega) ok
    have l := shift_meet ⟨5,6⟩ 1 ⟨8,9⟩ 0 (by decide +kernel) (u/2)
    have r := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) (u/2)
    dsimp [Prog.at] at l r
    rw [show 5+6*(u/2)=3*u+2 by omega,
        show 8+9*(u/2)=3*(3*(u/2)+2)+2 by omega] at l
    rw [show 1+2*(u/2)=u by omega, show 2+3*(u/2)=3*(u/2)+2 by omega] at r
    exact fun a => r (step (l a))
theorem reverse (u : Nat) (g : Guard u) : Converges (3*u+2) → Converges u := by
  obtain ⟨h,m,e,hg⟩ := g
  exact adaptive h u m e hg
#print axioms adaptive
#print axioms reverse
end ReverseAdaptiveQ64
