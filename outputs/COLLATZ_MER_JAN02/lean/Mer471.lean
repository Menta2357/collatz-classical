import Mer470
namespace Mer471
open Mer470 Mer422

def v (k : Nat) := k/40000000

theorem bern (a d n : Nat) : (a+n*d)*a^n ≤ a*(a+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc a ((a+d)^n)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (a+d) ih)
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.mul_assoc, Nat.mul_right_comm _ (a^n),
      Nat.mul_right_comm (a+n*d) (a^n)]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul,Nat.mul_add (a+n*d) a d]
    exact Nat.add_le_add_left (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right _ (by omega)) _

theorem ratio (a d r j b : Nat) (pa : 0<a) (hr : a≤r*d) (hb : r*j≤b) :
    2^j*a^b ≤ (a+d)^b := by
  have two : 2*a^r ≤ (a+d)^r := by
    apply Nat.le_of_mul_le_mul_left _ pa
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (bern a d r)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hb
  rw [hs,Nat.pow_add,Nat.pow_add (a+d),Nat.pow_mul,Nat.pow_mul (a+d),
    ← Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left two _) (Nat.pow_le_pow_left (by omega) _)

theorem rates (k : Nat) :
    2^v k*276520161280^Mer463.index k ≤ 276520501248^Mer463.index k ∧
    2^v k*999^(Mer463.clock k/1000) ≤ 1001^(Mer463.clock k/1000) ∧
    2^v k*2^(k-k/625) ≤ 2^k := by
  have idx : 813372*v k ≤ Mer463.index k := by
    unfold Mer463.index v
    by_cases h : k<40000000 <;> omega
  refine ⟨ratio 276520161280 339968 813372 _ _ (by decide) (by decide) idx,
    ratio 999 2 500 _ _ (by decide) (by decide) (by unfold Mer463.clock; omega),?_⟩
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)

theorem collect (a b c d e f g : Nat)
    (h : a*b≤c) (i : a*d≤e) (j : a*f≤g) :
    a*(e*(48*b*g+c*(56*f))+c*(d*g)) ≤ e*c*(105*g) := by
  calc
    _ = e*(48*(a*b)*g+c*(56*(a*f)))+c*((a*d)*g) := by
      simp only [Nat.mul_add]; congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl
    _ ≤ e*(48*c*g+c*(56*g))+c*(e*g) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ j))))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ i))
    _ = _ := by
      rw [show 105=48+56+1 by decide,Nat.add_mul,Nat.add_mul,Nat.one_mul,
        Nat.mul_add,Nat.mul_add (e*c),Nat.mul_add (e*c)]
      congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl

theorem price (k : Nat) : 2^v k*cost k ≤ scale k*(105*2^k) :=
  collect _ _ _ _ _ _ _ (rates k).1 (rates k).2.1 (rates k).2.2

theorem octave (k : Nat) :
    count (2^k) (pair k)*2^v k ≤ 210*2^k ∧
    count (2^k) (fun j => fails k (2^k+j))*2^v k ≤ 105*2^k := by
  by_cases hk : 321551≤k
  · obtain ⟨_,p,q⟩ := Mer470.octave k hk
    have pos : 0<scale k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    constructor
    · apply Nat.le_of_mul_le_mul_left _ pos
      rw [← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ p)
      rw [Nat.mul_assoc, Nat.mul_comm (cost k)]
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (price k))
      rw [show 210=2*105 by decide]
      exact Nat.le_of_eq (by ac_rfl)
    · apply Nat.le_of_mul_le_mul_left _ pos
      rw [← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ q)
      rw [Nat.mul_comm]
      exact price k
  · have small (P : Nat → Bool) : count (2^k) P ≤ 2^k := by
      simpa [count] using List.length_filter_le P (List.range (2^k))
    rw [show v k=0 by unfold v; omega,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
    exact ⟨Nat.le_trans (small _) (by omega),Nat.le_trans (small _) (by omega)⟩

end Mer471
