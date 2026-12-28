import NexoPositive2PhysicalV2
import NexoPositive2AdmitV1
namespace Positive2Paid
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open Positive2Physical
set_option maxHeartbeats 6000000
theorem inv (n : Nat) : Converges (CommonReverse9.F n) ↔ Converges n := by
  have E : CommonReverse9.F n=TerrasClock.shortcut n := by
    unfold CommonReverse9.F TerrasClock.shortcut
    split <;> split <;> omega
  rw [E]
  have H := converges_shift n 1
  change Converges (TerrasClock.shortcut n) ↔ Converges n at H
  exact H
def J (k : Bool) (e f u : Nat) : Nat := source (Positive2Admit.center k) (2^e*3^f*u)
theorem guard (k : Bool) (e f u : Nat) (hf : 3≤f) : Positive2Admit.Guard k (J k e f u) 0 := by
  apply Positive2Admit.guardFrom
  · have H : 2^20 ∣ 2^30*(2^e*3^f*u) := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by decide : 20≤30)) _
    unfold J source Positive2Admit.dyad Positive2Admit.base
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd H]
    cases k <;> decide
  · have H0 : 27∣3^f := Nat.pow_dvd_pow 3 hf
    have H : 27∣2^30*(2^e*3^f*u) := by
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd H0 _) _) _
    unfold J source
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd H]
    cases k <;> decide
theorem paid (k : Bool) (A e f u : Nat) (hf : 3≤f)
    (bound : 4096*(2*J k e f u+1)<729*(2*A+1)) (get : Get A) : Transfer (J k e f u) := by
  apply Positive2Admit.pointPaid k A _ (guard k e f u hf) _ bound get
  unfold J source;cases k <;> simp [Positive2Admit.center] <;> omega
theorem lift (a b e f u : Nat) :
    2+2^a*3^b*(2^e*3^f*u)=point (a+e) (b+f) u := by
  unfold point
  rw [Nat.pow_add,Nat.pow_add]
  congr 1;ac_rfl
theorem down (A e f u a b c d : Nat) (hf : 3≤f)
    (ha : a+2*b=29+e+2*f) (hb : c+2*d=28+e+2*f)
    (bound : 4096*(2*J true e f u+1)<729*(2*A+1)) (get : Get A) :
    Converges (point a b u) → Converges (point c d u) := by
  have H := paid true A e f u hf bound get
  change Converges (3*source 187 (2^e*3^f*u)+2) → Converges (27*source 187 (2^e*3^f*u)+20) at H
  have X := CommonReverse9.iterateC Converges inv 29 (3*source 187 (2^e*3^f*u)+2)
  have Y := CommonReverse9.iterateC Converges inv 24 (27*source 187 (2^e*3^f*u)+20)
  rw [downX] at X
  rw [downY] at Y
  rw [show 2+9565938*(2^e*3^f*u)=point (1+e) (14+f) u by exact lift 1 14 e f u] at X
  rw [show 2+11337408*(2^e*3^f*u)=point (6+e) (11+f) u by exact lift 6 11 e f u] at Y
  intro h
  exact (Positive2Physical.equal Converges inv (6+e) (11+f) c d u (by omega)).mp
    (Y.mpr (H (X.mp ((Positive2Physical.equal Converges inv a b (1+e) (14+f) u (by omega)).mp h))))
theorem up (A e f u a b c d : Nat) (hf : 3≤f)
    (ha : a+2*b=29+e+2*f) (hb : c+2*d=30+e+2*f)
    (bound : 4096*(2*J false e f u+1)<729*(2*A+1)) (get : Get A) :
    Converges (point a b u) → Converges (point c d u) := by
  have H := paid false A e f u hf bound get
  change Converges (3*source 135 (2^e*3^f*u)+2) → Converges (27*source 135 (2^e*3^f*u)+20) at H
  have X := CommonReverse9.iterateC Converges inv 27 (3*source 135 (2^e*3^f*u)+2)
  have Y := CommonReverse9.iterateC Converges inv 30 (27*source 135 (2^e*3^f*u)+20)
  rw [upX] at X
  rw [upY] at Y
  rw [show 2+12754584*(2^e*3^f*u)=point (3+e) (13+f) u by exact lift 3 13 e f u] at X
  rw [show 2+14348907*(2^e*3^f*u)=point (0+e) (15+f) u by exact lift 0 15 e f u] at Y
  intro h
  exact (Positive2Physical.equal Converges inv (0+e) (15+f) c d u (by omega)).mp
    (Y.mpr (H (X.mp ((Positive2Physical.equal Converges inv a b (3+e) (13+f) u (by omega)).mp h))))
#print axioms down
#print axioms up
end Positive2Paid
