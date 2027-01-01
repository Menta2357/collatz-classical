import NexoOrigin46c
import NexoMeet48
namespace NexoJoint49
open CollatzCharacterBridge.CoberturaInverted NexoJ47 NexoMeet48
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 380000
set_option exponentiation.threshold 8192
private theorem cap (m x y : Nat) (he : 2 ∣ m) (hx : x+1=3*2^m) (hy : y=9*2^m-1) :
    orbit y (m+2) = orbit x (m+2) := by
  have pos : 0<(2:Nat)^m := Nat.pow_pos (by decide)
  have e : y+1=9*2^m := by omega
  exact (meet m x y he hx e).symm
private theorem core (m i j r d k l : Nat) (hi : 9*i+7=2^m) (hj : 9*j+7=2^k*r)
    (hr : 3^k*(3*r)+9*d=9*(2^l*2^m)) (hd : 9*d+1=2^l) (he : 2 ∣ m) :
    orbit (Y j) ((k+l)+(m+2)) = orbit (Y i) (m+2) := by
  have jy : Y j+1=2^k*(3*r) := by
    calc
      _ = 3*(9*j+7) := by unfold Y; ring
      _ = _ := by rw [hj]; ring
  have v := odds k (3*r) (Y j) jy
  have t : orbit (Y j) k + 1 + 9*d = 2^l*(9*2^m) := by
    rw [v,hr]; ring
  have cut (w b x : Nat) (u : w+1+9*d=b*(9*x)) (e : 9*d+1=b) (pos : 0<x) :
      w=b*(9*x-1) := by
    suffices z : w+b=b*(9*x-1)+b from Nat.add_right_cancel z
    calc
      w+b=w+1+9*d := by omega
      _ = b*(9*x) := u
      _ = b*(9*x-1)+b := by
        rw [← Nat.mul_succ]
        exact congrArg (b * ·) (show 9*x=(9*x-1).succ by omega)
  have p := cut _ _ _ t hd (Nat.pow_pos (by decide : 0<2))
  rw [orbit_add,orbit_add (Y j) k l,p,evens]
  apply cap m _ _ he _ rfl
  rw [← hi];unfold Y;ring
theorem right (m i j r : Nat) (hi : 9*i+7=2^m) (hj : 9*j+7=2^1102*r)
    (hr : 3^1101*r+PrincipalJKL.D=2^(m+114)) (he : 2 ∣ m) :
    orbit (Y j) (1216+(m+2)) = orbit (Y i) (m+2) := by
  have y : 3^1101*r+PrincipalJKL.D=2^114*2^m := by rw [hr,Nat.pow_add,Nat.mul_comm]
  have scale (a b r d x : Nat) (h : a*r+d=x) (e : b=3*a) : b*(3*r)+9*d=9*x := by
    rw [← h,e];ring
  exact core m i j r PrincipalJKL.D 1102 114 hi hj (scale _ _ _ _ _ y (by decide +kernel)) (by decide +kernel) he
theorem reduce (m i j r : Nat) (hi : 9*i+7=2^m) (hj : 9*j+7=2^1102*r)
    (hr : 3^1101*r+PrincipalJKL.D=2^(m+114)) (he : 2 ∣ m)
    (cr : Converges r) (pay : Transfer j) : Transfer i := by
  intro _
  have x := (converges_shift (X j) 1102).mp ((left j r hj).symm ▸ cr)
  have y := (converges_shift (Y j) (1216+(m+2))).mpr (pay x)
  rw [right m i j r hi hj hr he] at y
  exact (converges_shift _ _).mp y
end NexoJoint49
