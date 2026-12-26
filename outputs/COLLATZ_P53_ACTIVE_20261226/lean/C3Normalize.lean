import C3Terminal
namespace C3Normalize
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open C3Terminal (End terminal)
set_option maxHeartbeats 400000

theorem normalize (n v d : Nat) (eq : v+1=2^n*d) (g : End (3^n*d)) :
    Converges v → Converges (27*v+26) := by
  induction n generalizing v d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq g
    rw [←eq] at g
    exact terminal g
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq g
    rw [show 2^n*(2*d)=2*(2^n*d) by ac_rfl] at eq
    have core := ih (3*(v/2)+2) (3*d)
      (by rw [show 2^n*(3*d)=3*(2^n*d) by ac_rfl];omega) g
    have f := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (v/2)
    have r := shift_meet ⟨80,81⟩ 0 ⟨53,54⟩ 1 (by decide +kernel) (v/2)
    dsimp [Prog.at] at f r
    rw [show 1+2*(v/2)=v by omega,
        show 2+3*(v/2)=3*(v/2)+2 by omega] at f
    rw [show 80+81*(v/2)=27*(3*(v/2)+2)+26 by omega,
        show 53+54*(v/2)=27*v+26 by omega] at r
    exact fun a => r (core (f a))
end C3Normalize
