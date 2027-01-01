import R370BurninUniform
import K2Delayed

namespace R370DyadicRounding
open R370Multi R370GeneralFrame R370UniformDensity R370IntervalDensity
open R370BurninMoments R370BurninUniform R370PolynomialHorizon
open R370PotentialDrift R370PhysicalMajorant R370GeneralState
open R370PhysicalPrefix (Payload Valid)
open R370CycleIteration (maxL)
open TerrasClock (orbit shortcut oddCount orbit_succ)
open K2Delayed (affine slope)

theorem orbit_book_bound (r k : Nat) :
    2^k*(orbit r k+1)≤3^oddCount r k*(r+2^k) := by
  induction k with
  | zero => simp [orbit,oddCount]
  | succ k ih =>
    rw [orbit_succ]
    change 2^(k+1)*(shortcut (orbit r k)+1)≤
      3^(oddCount r k+(if orbit r k%2=1 then 1 else 0))*(r+2^(k+1))
    by_cases h : orbit r k%2=1
    · simp only [shortcut,if_pos h,pow_succ]
      have he : 2*((3*orbit r k+1)/2+1)=3*(orbit r k+1) := by omega
      have hh := Nat.mul_le_mul_left 3 ih
      calc
        _ = 3*(2^k*(orbit r k+1)) := by
          calc
            _ = 2^k*(2*((3*orbit r k+1)/2+1)) := by ring
            _ = _ := by rw [he]; ring
        _ ≤ 3*(3^oddCount r k*(r+2^k)) := hh
        _ ≤ _ := by
          have hr : r+2^k≤r+2^k*2 := by omega
          nlinarith only [Nat.mul_le_mul_left (3*3^oddCount r k) hr]
    · simp only [shortcut,if_neg h,Nat.add_zero,pow_succ]
      have he : 2*(orbit r k/2+1)≤orbit r k+2 := by omega
      have hpow : 1≤3^oddCount r k := by
        have hp : 0<3^oddCount r k := by positivity
        omega
      have hh := Nat.mul_le_mul_left (2^k) he
      have hm := Nat.mul_le_mul_right (2^k) hpow
      nlinarith only [ih,hh,hm]

theorem residue_orbit_bound (r k : Nat) (hr : r<2^k) :
    orbit r k<2*3^oddCount r k := by
  have hb := orbit_book_bound r k
  have hp : 0<2^k := by positivity
  have h3 : 0<3^oddCount r k := by positivity
  have hh : r+2^k<2*2^k := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left hh h3
  by_contra hn
  have hl := Nat.mul_le_mul_left (2^k) (Nat.le_of_not_gt hn)
  have hle : 2^k*orbit r k≤2^k*(orbit r k+1) := Nat.mul_le_mul_left _ (by omega)
  have hlt := (hle.trans hb).trans_lt hmul
  have he : 3^oddCount r k*(2*2^k)=2^k*(2*3^oddCount r k) := by ring
  rw [he] at hlt
  exact (not_lt_of_ge hl) hlt

def roundingFrame (r k : Nat) : Frame :=
  ⟨0,orbit r k,1,3^oddCount r k,⟨oddCount r k,orbit r k⟩⟩

theorem rounding_valid (r k : Nat) : (roundingFrame r k).valid := by
  unfold Frame.valid
  simp [roundingFrame,Rel,p,Canon]

theorem rounding_physical (r k v : Nat) :
    iter (r+2^k*v) k=(roundingFrame r k).upper v := by
  rw [iter_eq,affine _ _ _ _ (by simp)]
  simp [roundingFrame,Frame.upper,slope,Nat.add_comm]

def roundingPayload (r k : Nat) : Payload := ⟨(roundingFrame r k).s,2⟩

theorem rounding_payload_valid (r k : Nat) (hr : r<2^k) : Valid (roundingPayload r k) := by
  refine ⟨(rounding_valid r k).2.2.2,by norm_num [roundingPayload],?_⟩
  have hpow := residue_orbit_bound r k hr
  have hden : 0<(3:ℚ)^oddCount r k := by positivity
  have hsep : separation (roundingFrame r k).s≤2 := by
    unfold separation roundingFrame
    simp
    apply (div_le_iff₀ hden).mpr
    exact_mod_cast hpow.le
  have hw := weight_le_one (roundingFrame r k).s
  have hw0 := weight_nonneg (roundingFrame r k).s
  have hs0 := sep_nonnegative (roundingFrame r k).s
  have hw2 : weight (roundingFrame r k).s^2≤1 := by nlinarith
  unfold roundingPayload potentialSq
  dsimp only
  nlinarith only [mul_le_mul_of_nonneg_right hw2 hs0,hsep]

theorem rounding_interval (P : Nat→Prop) (inv : ∀ x n,P (iter x n)↔P x)
    (r k j n a m : Nat) (hr : r<2^k) (hj : 0<j)
    (hn : horizon (roundingFrame r k).s j≤n) :
    seg (mismatch P (roundingFrame r k)) a m≤
      ((31933+cost)/(j:ℚ))*m+((31933+cost)/(j:ℚ)+1)*(2:ℚ)^n := by
  let e : ℚ := (31933+cost)/(j:ℚ)
  have he : 0≤e := by
    unfold e
    exact div_nonneg (by linarith [cost_nonneg]) (by positivity)
  have hb : ∀ v,seg (defect (roundingFrame r k) n) (2^n*v) (2^n)≤e*(2^n:Nat) := by
    intro v
    rw [defect_block]
    push_cast
    apply (general_block_sum_le (roundingFrame r k) (rounding_valid r k) n v).trans
    have h := payload_polynomial (roundingPayload r k) (rounding_payload_valid r k hr) j n hj hn
    simp only [roundingPayload] at h
    convert h using 1; unfold e; ring
  have h := arbitrary_interval_bound (defect (roundingFrame r k) n) (2^n) (by positivity)
    e he hb (by intro i; unfold defect; split <;> norm_num)
    (by intro i; unfold defect; split <;> norm_num) a m
  have h' := (seg_le _ _ a m (mismatch_le P inv (roundingFrame r k) n)).trans h
  exact_mod_cast h'

theorem rounding_mismatch_eq (P : Nat→Prop) (inv : ∀ x n,P (iter x n)↔P x)
    (r k v : Nat) :
    mismatch P (roundingFrame r k) v =
    (@ite ℚ (P v↔P (r+2^k*v)) (Classical.propDecidable _) 0 1) := by
  classical
  have h := inv (r+2^k*v) k
  rw [rounding_physical] at h
  unfold mismatch
  have hl : (roundingFrame r k).lower v=v := by simp [roundingFrame,Frame.lower]
  rw [hl,h]
  by_cases hh : P v↔P (r+2^k*v) <;> simp [hh]

end R370DyadicRounding
