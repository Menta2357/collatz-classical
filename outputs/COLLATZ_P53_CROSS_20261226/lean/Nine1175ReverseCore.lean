import Nine1175Sample5V2
import ShadowMacroSymm

namespace Nine1175Reverse
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem terminalFromS (s l d : Nat) (seq : s=1+4^l*d)
    (ok : ReverseQ64.Terminal (3^l*d)) :
    Converges (3*(2*s)-2) → Converges (2*s) := by
  have pos : 0<s := by omega
  let n := s-1
  have se : s=1+n := by dsimp [n]; omega
  have g : ForwardQ64.MinusGuard s := ⟨l,d,seq,ok⟩
  have core := ShadowMacroSymm.minus s g
  have L := shift_meet ⟨4,6⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) n
  have R := shift_meet ⟨1,1⟩ 0 ⟨2,2⟩ 1 (by decide +kernel) n
  dsimp [Prog.at] at L R
  simp only [Nat.one_mul] at R
  rw [show 4+6*n=3*(2*s)-2 by omega,
      show 2+3*n=3*s-1 by omega] at L
  rw [show 1+n=s by omega,
      show 2+2*n=2*s by omega] at R
  exact fun H => R (core (L H))

theorem normalizeFromTerminal (h b : Nat)
    (terminal : Converges (3*(1+3^h*b)-2) → Converges (1+3^h*b)) :
    Converges (1+3*(4^h*b)) → Converges (1+4^h*b) := by
  induction h generalizing b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at terminal ⊢
    rw [show 3*(1+b)-2=1+3*b by omega] at terminal
    exact terminal
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at terminal ⊢
    have step := ih (3*b) terminal
    have L := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*b)
    have R := shift_meet ⟨1,12⟩ 2 ⟨1,9⟩ 0 (by decide +kernel) (4^h*b)
    dsimp [Prog.at] at L R
    rw [show 4^h*(4*b)=4*(4^h*b) by ac_rfl]
    rw [show 3*(4*(4^h*b))=12*(4^h*b) by omega]
    have hn : 4^h*(3*b)=3*(4^h*b) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*b))=9*(4^h*b) by omega] at step
    exact fun H => L (step (R H))

end Nine1175Reverse
