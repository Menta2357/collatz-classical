import NexoAffine107
namespace NexoFoldBridge131
open NexoJ47 NexoAffine107 CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut orbit_add)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192
def Fold (v n : Nat) := orbit (3*v-1) n=orbit (9*v-1) n
theorem meet (m a x y n : Nat) (fold : Fold (3^m*a) n)
    (hx : x+1=3*(2^m*a)) (hy : y+1=9*(2^m*a)) :
    orbit y (m+n) = orbit x (m+n) := by
  have xx := odds m (3*a) x (by rw [hx];ring)
  have yy := odds m (9*a) y (by rw [hy];ring)
  rw [orbit_add,orbit_add]
  rw [show 3^m*(3*a)=3*(3^m*a) by ring] at xx
  rw [show 3^m*(9*a)=9*(3^m*a) by ring] at yy
  rw [show orbit y m=9*(3^m*a)-1 by omega, show orbit x m=3*(3^m*a)-1 by omega]
  exact Eq.symm fold
theorem core (m i j r d k l a n : Nat) (hi : 9*i+7=(2^m*a)) (hj : 9*j+7=2^k*r)
    (hr : 3^k*(3*r)+9*d=9*(2^l*(2^m*a))) (hd : 9*d+1=2^l) (pa : 0<a) (fold : Fold (3^m*a) n) :
    orbit (Y j) ((k+l)+(m+n)) = orbit (Y i) (m+n) := by
  have jy : Y j+1=2^k*(3*r) := by
    calc
      _ = 3*(9*j+7) := by unfold Y; ring
      _ = _ := by rw [hj]; ring
  have v := odds k (3*r) (Y j) jy
  have t : orbit (Y j) k + 1 + 9*d = 2^l*(9*(2^m*a)) := by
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
  have p := cut _ _ _ t hd (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) pa)
  rw [orbit_add,orbit_add (Y j) k l,p,evens]
  apply meet m a _ _ n fold
  · rw [← hi];unfold Y;ring
  · have hpos : 0<2^m*a := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) pa
    omega
end NexoFoldBridge131
