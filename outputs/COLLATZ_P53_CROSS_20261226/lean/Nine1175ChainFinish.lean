import Nine1175Chain

namespace Nine1175Chain
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option linter.unnecessarySimpa false

theorem double (x : Nat) : Converges x → Converges (2*x) := by
  have H := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) x
  dsimp [Prog.at] at H
  simpa only [Nat.zero_add, Nat.one_mul] using H

theorem evenRun (h s : Nat) : Converges s → Converges (2^h*s) := by
  induction h with
  | zero => simpa using (id : Converges s → Converges s)
  | succ h ih =>
    intro H
    have T := double (2^h*s) (ih H)
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using T

theorem normalize (h a : Nat) (ha : 0<a) :
    Converges (2^h*a-1) → Converges (3^h*a-1) := by
  induction h generalizing a with
  | zero => simpa using (id : Converges (a-1) → Converges (a-1))
  | succ h ih =>
    let x := 2^h*a
    have hx : 0<x := by
      dsimp [x]
      exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < (2:Nat))) ha
    have one := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (x-1)
    dsimp [Prog.at] at one
    have xeq : x=1+(x-1) := by omega
    rw [show 1+2*(x-1)=2*x-1 by omega,
        show 2+3*(x-1)=3*x-1 by omega] at one
    intro H
    have H' : Converges (3*x-1) := one (by
      simpa only [Nat.pow_succ, x, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H)
    have T := ih (3*a) (Nat.mul_pos (by decide) ha)
    apply (show Converges (3^(h+1)*a-1) from ?_)
    · simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        (T (by simpa only [x, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H'))

theorem terminal (h s : Nat) (hh : 3≤h) (hs : 0<s)
    (g : ChainGuard s (h-1)) (meet : Nine1175Q4Port.Meet s) :
    Converges (9*(2^h*s)-1) → Converges (2^h*s) := by
  intro H
  have A := normalize h (9*s) (Nat.mul_pos (by decide) hs)
  have H1 : Converges (3^h*(9*s)-1) := A (by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H)
  have H2 : Converges (3^(3+(h-1))*s-1) := by
    have he : 3+(h-1)=h+2 := by omega
    rw [he]
    simpa only [Nat.pow_add, show (3:Nat)^2=9 by decide,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H1
  have H3 := chain s (h-1) g H2
  have H4 : Converges s := by
    obtain ⟨j,eq⟩ := meet
    have T := (converges_shift (27*s-1) j).mpr H3
    rw [eq] at T
    exact (converges_shift s j).mp T
  exact evenRun h s H4

theorem pay (k h s : Nat) (hh : 3≤h) (hs : 0<s)
    (eq : Nine1175Fast.q k=2^h*s)
    (g : ChainGuard s (h-1)) (meet : Nine1175Q4Port.Meet s) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  exact terminal h s hh hs g meet

end Nine1175Chain
