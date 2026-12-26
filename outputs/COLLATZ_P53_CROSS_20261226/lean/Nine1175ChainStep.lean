import Nine1175Q8H3

namespace Nine1175Chain
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def StepGuard (B : Nat) : Prop := B%2=0 → ReverseQ64.GoodQ (B/2)

theorem step (B : Nat) (g : StepGuard B) :
    Converges (6*B+2) → Converges (2*B) := by
  by_cases odd : B%2=1
  · let u := B/2
    have be : B=2*u+1 := by dsimp [u]; omega
    have H := shift_meet ⟨8,12⟩ 2 ⟨2,4⟩ 2 (by decide +kernel) u
    dsimp [Prog.at] at H
    rw [show 8+12*u=6*B+2 by omega,
        show 2+4*u=2*B by omega] at H
    exact H
  · have even : B%2=0 := by omega
    let u := B/2
    have be : B=2*u := by dsimp [u]; omega
    have A := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) u
    have C := shift_meet ⟨0,1⟩ 0 ⟨0,4⟩ 2 (by decide +kernel) u
    dsimp [Prog.at] at A C
    simp only [Nat.zero_add,Nat.one_mul] at C
    rw [show 2+12*u=6*B+2 by omega] at A
    rw [show 4*u=2*B by omega] at C
    have bridge := ReverseQ64.bridge u (g even)
    rw [show 9*u+2=2+9*u by omega] at bridge
    exact fun H => C (bridge (A H))

end Nine1175Chain
