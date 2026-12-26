import ShadowLowBridge
namespace ShadowLowStep
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem nextBook (y z e : Nat) (odd : y%2=1) (ep : 0<e)
    (eq : 3*y+1=2^e*z) : orbit y e=z := by
  let v := y/2
  have E : y=1+2*v := by unfold v;omega
  have H := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at H
  have T : 2^e*z=2*(2^(e-1)*z) := by
    have Q : (2:Nat)^e=2*2^(e-1) := by
      calc
        (2:Nat)^e=2^(1+(e-1)) := by rw [show 1+(e-1)=e by omega]
        _=2*2^(e-1) := by rw [Nat.pow_add]
    rw [Q,Nat.mul_assoc]
  have F : 2+3*v=2^(e-1)*z := by omega
  rw [E,show e=1+(e-1) by omega,orbit_add,H,F]
  change orbit (2^(e-1)*z) (e-1)=z
  exact Shadow17Suffix.evenPeel _ _

theorem newFormula (J u c C w e y z : Nat)
    (ce : C+2^w=3*c) (eq : 3^J*u=c+2^w*y)
    (next : 3*y+1=2^e*z) :
    3^(J+1)*u=C+2^(w+e)*z := by
  calc
    3^(J+1)*u = 3*(3^J*u) := by rw [Nat.pow_succ];ac_rfl
    _ = 3*c+2^w*(3*y) := by rw [eq,Nat.mul_add];congr 1;ac_rfl
    _ = C+2^w*(3*y+1) := by rw [←ce,Nat.mul_add,Nat.mul_one];omega
    _ = C+2^(w+e)*z := by rw [next,Nat.pow_add,Nat.mul_assoc]

theorem auxBound (L B d : Nat) (hb : B=5∨B=7) :
    2*Shadow17Aux.E L B d≤3*L+2*d+1 := by
  unfold Shadow17Aux.E Shadow17Aux.e
  rcases hb with rfl|rfl <;> split <;>
      (try simp only [if_true,if_false,show (7:Nat)≠5 by decide,if_neg]) <;> omega
end ShadowLowStep
