import TailH200ZeroDyadic
namespace TailH200ZeroCRTV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TailH200TernaryZeroOne (last)
open TailH200ZeroDyadic (A zeroHit)
set_option maxHeartbeats 1500000
-- All arithmetic is constructive; both inverse constants are checked by reductions.
def D (h r t : Nat) : Nat :=
  10032*44287^h*(64*35983) + r*43^h*(177147*51) + (177147*64)*(t+1)
def J (h r t : Nat) : Nat := (2+4^h*D h r t)/177147
private theorem inv4 (h : Nat) : (4^h*44287^h)%177147=1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
        show 4^h*4*(44287^h*44287)=(4^h*44287^h)*(4*44287) by ac_rfl,
        Nat.mul_mod,ih] <;> decide
private theorem inv3 (h : Nat) : (3^h*43^h)%64=1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
        show 3^h*3*(43^h*43)=(3^h*43^h)*(3*43) by ac_rfl,
        Nat.mul_mod,ih] <;> decide
theorem modM (h r t : Nat) : (4^h*D h r t)%177147=10032 := by
  unfold D
  rw [Nat.mul_add,Nat.mul_add]
  have x : (4^h*(10032*44287^h*(64*35983)))%177147=10032 := by
    rw [show 4^h*(10032*44287^h*(64*35983))=(4^h*44287^h)*(10032*(64*35983)) by ac_rfl,
        Nat.mul_mod,inv4] <;> decide
  have y : (4^h*(r*43^h*(177147*51)))%177147=0 := by
    rw [show 4^h*(r*43^h*(177147*51))=177147*(4^h*r*43^h*51) by ac_rfl]
    simp
  have z : (4^h*(177147*64*(t+1)))%177147=0 := by
    rw [show 4^h*(177147*64*(t+1))=177147*(4^h*64*(t+1)) by ac_rfl]
    simp
  have xy : (4^h*(10032*44287^h*(64*35983)) + 4^h*(r*43^h*(177147*51)))%177147=10032 := by
    rw [Nat.add_mod,x,y] <;> decide
  rw [Nat.add_mod,xy,z] <;> decide
theorem mod64 (h r t : Nat) (hr : r<64) : (3^h*D h r t)%64=r := by
  unfold D
  rw [Nat.mul_add,Nat.mul_add]
  have x : (3^h*(10032*44287^h*(64*35983)))%64=0 := by
    rw [show 3^h*(10032*44287^h*(64*35983))=64*(3^h*10032*44287^h*35983) by ac_rfl]
    simp
  have y : (3^h*(r*43^h*(177147*51)))%64=r := by
    rw [show 3^h*(r*43^h*(177147*51))=(3^h*43^h)*(r*(177147*51)) by ac_rfl,
        Nat.mul_mod,inv3]
    rw [Nat.mul_mod r (177147*51) 64]
    have h1 : (177147*51)%64=1 := by decide
    rw [h1,Nat.mod_eq_of_lt hr]
    simp [Nat.mod_eq_of_lt hr]
  have z : (3^h*(177147*64*(t+1)))%64=0 := by
    rw [show 3^h*(177147*64*(t+1))=64*(3^h*177147*(t+1)) by ac_rfl]
    simp
  have xy : (3^h*(10032*44287^h*(64*35983)) + 3^h*(r*43^h*(177147*51)))%64=r := by
    rw [Nat.add_mod,x,y]
    simp [Nat.mod_eq_of_lt hr]
  rw [Nat.add_mod,xy,z]
  simp [Nat.mod_eq_of_lt hr]
theorem affineA (h r t : Nat) : A (J h r t)=2+4^h*D h r t := by
  have E := modM h r t
  unfold A J
  omega
theorem exactHeight (h t : Nat) : ¬4 ∣ D h 10 t := by
  intro hd
  obtain ⟨q,e⟩ := hd
  have E := mod64 h 10 t (by decide)
  rw [e,show 3^h*(4*q)=4*(3^h*q) by ac_rfl] at E
  omega
theorem hitAll (h t : Nat) : Transfer (last.at (2*J h 10 t)) := by
  apply zeroHit _ h (D h 10 t) (affineA h 10 t)
  have E := mod64 h 10 t (by decide)
  omega
theorem gap (h r t : Nat) : D h r (t+1)=D h r t+177147*64 := by
  unfold D
  omega
theorem stride (h r t : Nat) : J h r (t+1)=J h r t+64*4^h := by
  have E := affineA h r (t+1)
  have F := affineA h r t
  rw [gap,Nat.mul_add] at E
  rw [show 4^h*(177147*64)=177147*(64*4^h) by ac_rfl] at E
  unfold A at E F
  omega
-- A same-exact-height complement to this specific guard, not a counterexample to convergence.
theorem holdoutGuard (h t : Nat) : (2+3^h*D h 14 t)%64=16 ∧ ¬4 ∣ D h 14 t := by
  have H := mod64 h 14 t (by decide)
  constructor
  · omega
  · intro hd
    obtain ⟨q,e⟩ := hd
    rw [e,show 3^h*(4*q)=4*(3^h*q) by ac_rfl] at H
    omega
end TailH200ZeroCRTV2
