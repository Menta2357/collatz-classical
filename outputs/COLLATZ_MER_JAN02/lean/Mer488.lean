import Mer485
namespace Mer488
open Mer480 Mer481 Mer484

theorem transport (h t r V : Nat) (J : List Nat) (P : Nat → Bool)
    (le : t≤h) (hv : t+2≤V) (len : J.length≤V)
    (size : ∀ j ∈ J, 2^(2*r)*(band P j).length ≤ 3*V^2*2^j) :
    2^r*countHit h t (J.flatMap (band P)) ≤ 2*V^2*2^h := by
  have sq := filtered h t _ _ le J P size
  apply Nat.le_of_not_gt
  intro g
  apply Nat.not_lt_of_ge _ (Nat.pow_lt_pow_left g (show 2≠0 by decide))
  change (2^r*countHit h t (J.flatMap (band P)))^2 ≤ (2*V^2*2^h)^2
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 2]
  apply Nat.le_trans sq
  have grow : 3*V^2 ≤ 4*V^2 := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul len grow) hv))
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 2 h 2, Nat.mul_comm h 2, Nat.pow_mul 2 2]
  simp only [Nat.pow_two]
  apply Nat.le_of_eq
  rw [show 4=2*2 by decide]
  ac_rfl

theorem iterate (h t r V : Nat) (J : List Nat) (P : Nat → Bool)
    (le : t≤h) (hr : 350000*r≤t) (hv : t+2≤V)
    (len : J.length≤V) (reach : Reach h t J)
    (size : ∀ j ∈ J, 2^(2*r)*(band P j).length ≤ 3*V^2*2^j) :
    2^r*(band (stage t P) h).length ≤ 3*V^2*2^h := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (firstFail h t J P reach))
  rw [Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Mer482.dyadic h t r le (by omega))
    (transport h t r V J P le hv len size))
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul (show 2≤V by omega) (show 2≤V by omega)
  rw [Nat.pow_two]
  omega

theorem interval {k h t r : Nat} (P : Nat → Bool)
    (lo : t≤h) (hi : h≤k+5) (hr : 350000*r≤t)
    (size : ∀ j, 78*t/100≤j → j≤k+5 →
      2^(2*r)*(band P j).length ≤ 3*(Mer485.V k)^2*2^j) :
    2^r*(band (stage t P) h).length ≤ 3*(Mer485.V k)^2*2^h := by
  apply iterate h t r _ (Mer485.J k (78*t/100)) P lo hr
    (by unfold Mer485.V; omega) (Mer485.size ..) (Mer485.reach lo hi (by omega))
  intro j hj
  exact (Mer485.mem ..).mp hj |>.elim (size j)

end Mer488
