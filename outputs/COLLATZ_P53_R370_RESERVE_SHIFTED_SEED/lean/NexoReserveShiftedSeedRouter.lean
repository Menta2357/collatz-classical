import R370OrbitAdapter
import Base0TwoExceptions
namespace NexoReserveShiftedSeedRouter
open Pruned370
set_option maxHeartbeats 0
set_option maxRecDepth 8192
structure Route where
  u : Nat
  V : Nat
  a : Nat
  d : Nat
  tx : Nat
  sx : Nat
  ty : Nat
  sy : Nat
def O (p : Route) : Prog := ⟨p.a,p.d⟩
def K (p : Route) : Prog := ⟨8192*(319+512*p.u)-1,8192*512*p.V⟩
def X (p : Prog) : Prog := ⟨3*p.a+2,3*p.d⟩
def Y (p : Prog) : Prog := ⟨27*p.a+20,27*p.d⟩
theorem x_eval (p : Prog) (v : Nat) : (X p).eval v=3*p.eval v+2 := by
  simp [X,Prog.eval,Nat.mul_add,Nat.mul_assoc]; omega
theorem y_eval (p : Prog) (v : Nat) : (Y p).eval v=27*p.eval v+20 := by
  simp [Y,Prog.eval,Nat.mul_add,Nat.mul_assoc]; omega
def Good (p : Route) : Prop :=
  meet (X (O p)) p.tx (X (K p)) p.sx=true ∧
  meet (Y (K p)) p.sy (Y (O p)) p.ty=true
instance (p : Route) : Decidable (Good p) := by unfold Good; infer_instance
theorem source (p : Route) (v : Nat) : Transfer ((K p).eval v) := by
  have H := Base0TwoExceptions.reserveTransfer (319+512*(p.u+p.V*v)) (by omega)
  have E : Base0TwoExceptions.reserve (319+512*(p.u+p.V*v))=(K p).eval v := by
    unfold Base0TwoExceptions.reserve K Prog.eval
    simp only [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [E] at H
  exact (R370OrbitAdapter.transfer_eq _).mpr H
theorem pay (p : Route) (v : Nat) (ok : Good p) :
    CollatzCharacterBridge.CoberturaInverted.Transfer ((O p).eval v) := by
  obtain ⟨hx,hy⟩ := ok
  have P := source p v
  have HX : Conv (3*(O p).eval v+2) → Conv (3*(K p).eval v+2) := by
    intro H
    have E := meet_sound (X (O p)) p.tx (X (K p)) p.sx hx v
    rw [x_eval,x_eval] at E
    apply (conv_shift _ p.sx).mp
    rw [←E]
    exact (conv_shift _ p.tx).mpr H
  have HY : Conv (27*(K p).eval v+20) → Conv (27*(O p).eval v+20) := by
    intro H
    have E := meet_sound (Y (K p)) p.sy (Y (O p)) p.ty hy v
    rw [y_eval,y_eval] at E
    apply (conv_shift _ p.ty).mp
    rw [←E]
    exact (conv_shift _ p.sy).mpr H
  exact (R370OrbitAdapter.transfer_eq _).mp (fun H => HY (P (HX H)))
#print axioms source
#print axioms pay
end NexoReserveShiftedSeedRouter
