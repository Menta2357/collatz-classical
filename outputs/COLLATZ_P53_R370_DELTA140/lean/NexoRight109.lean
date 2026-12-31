import NexoAffine107
namespace NexoRight109
open NexoJ47 NexoAffine107 CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut orbit_add)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192
private theorem endPair (a x y : Nat) (hx : x+1=3*a) (hy : y+1=9*a)
    (h : a%4=1) : orbit x 2=orbit y 2 := by
  change shortcut (shortcut x)=shortcut (shortcut y)
  have ex : shortcut x=x/2 := by unfold shortcut; rw [if_neg (by omega)]
  have ey : shortcut y=y/2 := by unfold shortcut; rw [if_neg (by omega)]
  rw [ex,ey]
  unfold shortcut
  rw [if_pos (by omega : x/2%2=1),if_neg (by omega : ¬ y/2%2=1)]
  omega
theorem meet (m a x y : Nat) (he : 2 ∣ m) (ha : a%4=1)
    (hx : x+1=3*(2^m*a)) (hy : y+1=9*(2^m*a)) :
    orbit y (m+2) = orbit x (m+2) := by
  have hm : 3^m%4=1 := by
    obtain ⟨k,hk⟩ := he
    rw [hk,Nat.pow_mul,Nat.pow_mod]
    simp
  rw [orbit_add,orbit_add]
  symm
  apply endPair (3^m*a)
  · rw [show 3*(3^m*a)=3^m*(3*a) by ring]
    exact odds m (3*a) x (by rw [hx];ring)
  · rw [show 9*(3^m*a)=3^m*(9*a) by ring]
    exact odds m (9*a) y (by rw [hy];ring)
  · rw [Nat.mul_mod,hm,ha]
theorem positive (t : Nat) : 0<u t ∧ u t%4=1 := by
  have h : c%4=1 := by decide +kernel
  unfold u
  rw [Nat.mul_assoc]
  omega
private theorem core (m i j r d k l a : Nat) (hi : 9*i+7=(2^m*a)) (hj : 9*j+7=2^k*r)
    (hr : 3^k*(3*r)+9*d=9*(2^l*(2^m*a))) (hd : 9*d+1=2^l) (he : 2 ∣ m) (pa : 0<a) (ha : a%4=1) :
    orbit (Y j) ((k+l)+(m+2)) = orbit (Y i) (m+2) := by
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
  apply meet m a _ _ he ha
  · rw [← hi];unfold Y;ring
  · have hpos : 0<2^m*a := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) pa
    omega
theorem right (t i j r : Nat) (hi : 9*i+7=2^5336*u t) (hj : 9*j+7=2^1102*r)
    (hr : 3^1101*r+PrincipalJKL.D=2^5450*u t) :
    orbit (Y j) (1216+5338) = orbit (Y i) 5338 := by
  have y : 3^1101*r+PrincipalJKL.D=2^114*(2^5336*u t) := by
    rw [hr,←Nat.mul_assoc,←Nat.pow_add]
  have scale (a b r d x : Nat) (h : a*r+d=x) (e : b=3*a) : b*(3*r)+9*d=9*x := by
    rw [← h,e];ring
  exact core 5336 i j r PrincipalJKL.D 1102 114 (u t) hi hj (scale _ _ _ _ _ y (by decide +kernel)) (by decide +kernel) (by decide) (positive t).1 (positive t).2
theorem reduce (t i j r : Nat) (hi : 9*i+7=2^5336*u t) (hj : 9*j+7=2^1102*r)
    (hr : 3^1101*r+PrincipalJKL.D=2^5450*u t)
    (cr : Converges (X (idxA 0 t)) → Converges r)
    (pay : Transfer j) (rows : ∀ n : Nat, 0<n → n≤824 → Transfer (NexoMatch42.label w n t)) : Transfer i := by
  intro hx
  have h := cr (chain t ((anchor i t hi).mp hx) rows)
  have x := (converges_shift (X j) 1102).mp ((left j r hj).symm ▸ h)
  have y := (converges_shift (Y j) (1216+5338)).mpr (pay x)
  rw [right t i j r hi hj hr] at y
  exact (converges_shift _ _).mp y
end NexoRight109
