import Nine1175ChainStep

namespace Nine1175Chain
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def ChainGuard (s n : Nat) : Prop := ∀ j, j<n →
  ∃ B, 3^(3+j)*s=2*B+1 ∧ StepGuard B

theorem chain (s n : Nat) (g : ChainGuard s n) :
    Converges (3^(3+n)*s-1) → Converges (27*s-1) := by
  induction n with
  | zero =>
    rw [show (3:Nat)^3=27 by decide]
    exact fun H => H
  | succ n ih =>
    obtain ⟨B,e,gb⟩ := g n (by omega)
    have old : ChainGuard s n := by
      intro j hj
      exact g j (by omega)
    have poweq : 3^(3+(n+1))*s=3*(3^(3+n)*s) := by
      rw [show 3+(n+1)=(3+n)+1 by omega,Nat.pow_succ]
      ac_rfl
    have hi : 3^(3+(n+1))*s-1=6*B+2 := by rw [poweq,e]; omega
    have lo : 3^(3+n)*s-1=2*B := by rw [e]; omega
    intro H
    apply ih old
    rw [lo]
    exact step B gb (by simpa only [hi] using H)

end Nine1175Chain
