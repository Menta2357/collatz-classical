import Mer527

namespace Mer529
open TerrasClock Mer389
set_option exponentiation.threshold 1024

theorem floorBound {N U t r : Nat} (hn : 2048≤N) (stay : Mer527.Stays N U t)
    (cap : U≤2^r*N) : 41*t≤65*oddCount U t+41*r := by
  let q := oddCount U t
  have raw : 2048^q*2^t≤6145^q*2^r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<N by omega)
    rw [Nat.mul_assoc (6145^q)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (stay t (Nat.le_refl _)))
      (Nat.le_trans (Mer527.physical hn stay) (Nat.mul_le_mul_left _ cap))
  have p : (6145^q)^41≤(2^516)^q := by
    rw [←Nat.pow_mul,Nat.mul_comm q,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have e := Nat.pow_le_pow_left raw 41
  rw [Nat.mul_pow (6145^q)] at e
  have h := Nat.le_trans e (Nat.mul_le_mul_right _ p)
  rw [show 2048=2^11 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,
    ←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  change 41*t≤65*q+41*r
  omega

theorem window {N j r : Nat} (least : Least N) (hn : 2048≤N)
    (cap : orbit N j≤2^r*N) (t : Nat) :
    41*t≤65*oddCount (orbit N j) t+41*r := by
  apply floorBound hn _ cap
  intro i _
  rw [←orbit_add]
  exact Mer507.stays least _

theorem rates {N j r t : Nat} (least : Least N) (hn : 2048≤N)
    (cap : orbit N j≤2^r*N) :
    let Q := oddCount (orbit N j) t
    (41*r≤2*t → 3*t≤5*Q) ∧ (21*r≤t → 3*t≤5*Q) ∧ (41*r<2*t → 3*t<5*Q) := by
  have := window least hn cap t
  dsimp only
  omega

theorem high {N j r t : Nat} (least : Least N) (hn : 2048≤N)
    (few : 65*oddCount (orbit N j) t+41*r<41*t) : 2^r*N<orbit N j := by
  exact Nat.lt_of_not_ge (fun cap => Nat.not_le_of_lt few (window least hn cap t))

theorem high60 {N j r t : Nat} (least : Least N) (hn : 2048≤N)
    (long : 41*r<2*t) (few : 5*oddCount (orbit N j) t≤3*t) :
    2^r*N<orbit N j := by
  exact high (t:=t) least hn (by omega)

end Mer529
