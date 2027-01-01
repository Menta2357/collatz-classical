import R370PhysicalMajorant

namespace R370PotentialDrift
open R370Multi R370PhysicalMajorant R370RationalMajorant

def weight (s : State) : ℚ := r^s.d
def ratio (s : State) (e : Nat) : ℚ :=
  if s.B%2=0 then 1 else if e=0 ∨ s.d=0 then r else 1/r
def c (s : State) (e : Nat) : ℚ :=
  if multiplier s e=0 then c0 else c1
def coeff (s : State) (e : Nat) : ℚ := ratio s e * c s e
def potentialSq (s : State) : ℚ := (weight s)^2 * separation s
def renewQ (s : State) (e : Nat) (Q : ℚ) : ℚ := coeff s e * Q+weight s

theorem second_even (s : State) (e : Nat) (he : e≤1) (h : s.B%2=0) :
    second s e=e := by unfold second; omega
theorem second_odd (s : State) (e : Nat) (he : e≤1) (h : s.B%2≠0) :
    second s e=1-e := by unfold second; omega

theorem ratio_nonneg (s : State) (e : Nat) : 0≤ratio s e := by
  unfold ratio; split
  · norm_num
  · split <;> norm_num [r]
theorem weight_nonneg (s : State) : 0≤weight s := by unfold weight; exact pow_nonneg (by norm_num [r]) _
theorem c_nonneg (s : State) (e : Nat) : 0≤c s e := by
  unfold c; split <;> norm_num [c0,c1]
theorem ratio_cost (s : State) (e : Nat) : (ratio s e)^2/2≤1 := by
  unfold ratio; split
  · norm_num
  · split <;> norm_num [r]
theorem multiplier_le (s : State) (e : Nat) (he : e≤1) : multiplier s e≤1 := by
  unfold multiplier; split <;> omega
theorem c_square (s : State) (e : Nat) (he : e≤1) :
    (3:ℚ)^(multiplier s e)/2≤(c s e)^2 := by
  have H := multiplier_le s e he
  unfold c; split
  · rename_i h; rw [h]; norm_num [c0]
  · rename_i h; rw [show multiplier s e=1 by omega]; norm_num [c1]

theorem weight_child (s : State) (e : Nat) (he : e≤1) :
    weight (child s e) = ratio s e * weight s := by
  unfold weight ratio
  rw [child_height]
  by_cases hb : s.B%2=0
  · rw [if_pos hb,second_even s e he hb,
        if_neg (by omega : ¬s.d+e<e),show s.d+e-e=s.d by omega,one_mul]
  · rw [if_neg hb,second_odd s e he hb]
    have ee : e=0 ∨ e=1 := by omega
    rcases ee with h0|h1
    · simp [h0,pow_succ,mul_comm]
    · rw [h1]; simp
      by_cases hd : s.d=0
      · simp [hd]
      · rw [if_neg hd]
        have hh : s.d=(s.d-1)+1 := by omega
        conv_rhs => rw [hh,pow_succ]
        field_simp [r]
        ring

theorem potential_nonneg (s : State) : 0≤potentialSq s :=
  mul_nonneg (sq_nonneg _) (sep_nonnegative _)

theorem cert_renew (s : State) (e : Nat) (he : e≤1) (Q : ℚ)
    (hq : 0≤Q) (hx : potentialSq s≤Q^2) :
    0≤renewQ s e Q ∧ potentialSq (child s e)≤(renewQ s e Q)^2 := by
  have hw := weight_nonneg s
  have hr := ratio_nonneg s e
  have hc := c_nonneg s e
  constructor
  · unfold renewQ coeff
    exact add_nonneg (mul_nonneg (mul_nonneg hr hc) hq) hw
  · have hy : potentialSq (child s e) ≤ (ratio s e)^2*
      (((3:ℚ)^(multiplier s e)/2)*potentialSq s+(weight s)^2/2) := by
      unfold potentialSq
      rw [weight_child s e he]
      calc
        (ratio s e * weight s)^2 * separation (child s e) ≤
          (ratio s e * weight s)^2 * ((3:ℚ)^(multiplier s e)*separation s/2+1/2) :=
            mul_le_mul_of_nonneg_left (child_separation s e he) (sq_nonneg _)
        _ = _ := by ring
    exact scaled_step (potentialSq s) (potentialSq (child s e)) Q (weight s)
      (ratio s e) (c s e) ((3:ℚ)^(multiplier s e)/2)
      hx hq hw hr hc (c_square s e he) (potential_nonneg s) (ratio_cost s e) hy

theorem averageCoeff (s : State) : (coeff s 0+coeff s 1)/2≤(99:ℚ)/100 := by
  unfold coeff ratio c multiplier
  by_cases hb : s.B%2=0
  · rw [if_pos hb,if_pos hb,second_even s 0 (by decide) hb,second_even s 1 (by decide) hb]
    simp
    norm_num [c0,c1]
  · rw [if_neg hb,if_neg hb,second_odd s 0 (by decide) hb,second_odd s 1 (by decide) hb]
    simp
    by_cases hd : s.d=0
    · simp [hd]
      norm_num [r,c0]
    · simp [hd]
      norm_num [r,c0,c1]

theorem mean_renew (s : State) (Q : ℚ) (hq : 0≤Q) :
    (renewQ s 0 Q + renewQ s 1 Q)/2 ≤ (99:ℚ)/100*Q+weight s :=
  mean Q (weight s) (coeff s 0) (coeff s 1) hq (averageCoeff s)

end R370PotentialDrift
