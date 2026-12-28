import NexoPositive2ChainV1
import NexoPositive2ControlsV1
namespace Positive2Direct
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open Positive2Physical Positive2Paid Positive2Chain Positive2Controls
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
theorem allPrice (k : Bool) (c u F A D : Nat) (hc : f c≤F)
    (h0 : 4096*(2*187+1)<729*(2*A+1))
    (h1 : 4096*(2*(2^31*3^F))≤729*(2*D)) :
    4096*(2*src k c u+1)<729*(2*(A+D*u)+1) := by
  have B := srcBound k c u F hc
  have L := Nat.mul_le_mul_left 4096 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 B) 1)
  have S := Nat.mul_le_mul_right u h1
  apply Nat.lt_of_le_of_lt L
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at S h0 ⊢
  omega

def A167 : Nat := 1187219818797079246359216394494893109429652260923754966109450194834139312203841965882204006567+1338008412784320453399348642770560233799371743506709670790405432741892729774928607484980494336*39
def D167 : Nat := 1338008412784320453399348642770560233799371743506709670790405432741892729774928607484980494336*2^1488
def A1021 : Nat := 119614854961142266379845060707634626191851613181
def D1021 : Nat := 200546286364231604533658124288*2^35*2^792

theorem bridge167 (u : Nat) (get : Get (A167+D167*u)) :
    Converges (w167+2^1488*(3^180*u)) → Converges (z167+2^1488*(3^180*u)) := by
  have X := Positive2Lift.liftMore 1488 1488 w167 (3^180*u) (by decide)
  have Y := Positive2Lift.liftMore 1472 1488 z167 (3^180*u) (by decide)
  rw [w167Iter,w167Odds,show 1488-1488=0 by decide] at X
  rw [z167Iter,z167Odds,show 1488-1472=16 by decide] at Y
  rw [show 2+2^0*3^756*(3^180*u)=point 0 936 u by
    unfold point; rw [show 936=756+180 by decide,Nat.pow_add];ac_rfl] at X
  rw [show 2+2^16*3^746*(3^180*u)=point 16 926 u by
    unfold point;rw [show 926=746+180 by decide,Nat.pow_add];ac_rfl] at Y
  have P := downChain (A167+D167*u) 1872 4 u (by decide) (fun q hq =>
    allPrice true (1872-q) u 921 A167 D167 (by unfold f;omega) (by decide +kernel) (by decide +kernel)) get
  have C0 := Positive2Physical.equal Converges inv 0 936 (1872%2) (1872/2) u (by decide)
  have C1 := Positive2Physical.equal Converges inv ((1872-4)%2) ((1872-4)/2) 16 926 u (by decide)
  have L := CommonReverse9.iterateC Converges inv 1488 (w167+2^1488*(3^180*u))
  have R := CommonReverse9.iterateC Converges inv 1472 (z167+2^1488*(3^180*u))
  rw [X] at L
  rw [Y] at R
  exact fun H => R.mp (C1.mp (P (C0.mp (L.mpr H))))

theorem bridge1021 (u : Nat) (get : Get (A1021+D1021*u)) :
    Converges (z1021+2^792*(3^77*u)) → Converges (h1021+2^792*(3^80*u)) := by
  have X := Positive2Lift.liftMore 521 792 z1021 (3^77*u) (by decide)
  have Y := Positive2Lift.liftMore 792 792 h1021 (3^80*u) (by decide)
  rw [z1021Iter,z1021Odds,show 792-521=271 by decide] at X
  rw [h1021Iter,h1021Odds,show 792-792=0 by decide] at Y
  rw [show 2+2^271*3^237*(3^77*u)=point 271 314 u by
    unfold point;rw [show 314=237+77 by decide,Nat.pow_add];ac_rfl] at X
  rw [show 2+2^0*3^405*(3^80*u)=point 0 485 u by
    unfold point;rw [show 485=405+80 by decide,Nat.pow_add];ac_rfl] at Y
  have P := upChain (A1021+D1021*u) 899 71 u (by decide) (fun q hq =>
    allPrice false (899+q) u 470 A1021 D1021 (by unfold f;omega) (by decide +kernel) (by decide +kernel)) get
  have C0 := Positive2Physical.equal Converges inv 271 314 (899%2) (899/2) u (by decide)
  have C1 := Positive2Physical.equal Converges inv ((899+71)%2) ((899+71)/2) 0 485 u (by decide)
  have L := CommonReverse9.iterateC Converges inv 521 (z1021+2^792*(3^77*u))
  have R := CommonReverse9.iterateC Converges inv 792 (h1021+2^792*(3^80*u))
  rw [X] at L
  rw [Y] at R
  exact fun H => R.mp (C1.mp (P (C0.mp (L.mpr H))))
#print axioms bridge167
#print axioms bridge1021
end Positive2Direct
