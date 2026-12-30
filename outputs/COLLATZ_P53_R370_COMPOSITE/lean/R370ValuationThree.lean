import R370ParityCount

/-! Exact dyadic order of 3^i - 1 and finite counts for this coefficient. -/
namespace R370ValuationThree
open R370ParityPrefix (v₂ solutions solution_count odd_slope)

def s (i : Nat) : Nat := if i%2=1 then 1 else 2+v₂ (i:Int)

private theorem double_val (x : Int) (nz : x ≠ 0) : v₂ (2*x) = v₂ x + 1 := by
  rw [v₂, if_neg (by omega : ¬ (2*x=0 ∨ (2*x)%2=1)), Int.mul_ediv_cancel_left _ (by decide : (2:Int)≠0)]

private theorem odd_val (q : Int) (odd : q%2=1) : v₂ q=0 := by
  rw [v₂, if_pos (Or.inr odd)]

private theorem val_factored (n : Nat) (q : Int) (odd : q%2=1) :
    v₂ (2^n*q) = n := by
  induction n with
  | zero => rw [Int.pow_zero, Int.one_mul, odd_val q odd]
  | succ n ih =>
    have nz : (2:Int)^n*q ≠ 0 := Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)
    rw [Int.pow_succ', Int.mul_assoc, double_val _ nz, ih]

-- The first squaring of an odd exponent contributes two factors of two.
-- Each subsequent squaring contributes one.
theorem pow_mod_eight (j : Nat) : (3:Int)^j % 8 = if j%2=1 then 3 else 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Int.pow_succ]
    split at ih <;> split <;> omega

private theorem s_double (j : Nat) (pos : 0<j) :
    s (2*j) = s j + (if j%2=1 then 2 else 1) := by
  have E : ((2*j:Nat):Int)=2*(j:Int) := by omega
  unfold s
  rw [if_neg (by omega : ¬(2*j%2=1)), E, double_val _ (by omega)]
  by_cases odd : j%2=1
  · rw [if_pos odd, if_pos odd, odd_val _ (by omega : (j:Int)%2=1)]
  · rw [if_neg odd, if_neg odd]; omega

private theorem square (j : Nat) :
    (3:Int)^(2*j)-1 = (3^j-1)*(3^j+1) := by
  have E : ∀ n : Nat, (3:Int)^(j+n)=3^j*3^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ 3 n,Int.mul_assoc]
  rw [show 2*j=j+j by omega, E, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
  omega

theorem odd_factor (i : Nat) (pos : 0<i) :
    ∃ q : Int, q%2=1 ∧ (3:Int)^i-1=2^(s i)*q := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases odd : i%2=1
    · have h := pow_mod_eight i
      rw [if_pos odd] at h
      rw [s,if_pos odd,show (2:Int)^1=2 by decide]
      refine ⟨(3^i-1)/2,?_,?_⟩ <;> omega
    · obtain ⟨j,rfl⟩ : ∃ j : Nat, i=2*j := ⟨i/2, by omega⟩
      obtain ⟨q,hq,eq⟩ := ih j (by omega) (by omega)
      have h := pow_mod_eight j
      rw [square,eq,s_double j (by omega)]
      by_cases hj : j%2=1
      · rw [if_pos hj] at h ⊢
        have extra : (3:Int)^j+1 = 2*2*((3^j+1)/4) := by omega
        refine ⟨q*((3^j+1)/4), ?_, ?_⟩
        · rw [Int.mul_emod, hq, show ((3:Int)^j+1)/4%2=1 by omega]; decide
        · conv => lhs; rw [extra]
          rw [Int.pow_succ,Int.pow_succ]; ac_rfl
      · rw [if_neg hj] at h ⊢
        have extra : (3:Int)^j+1 = 2*((3^j+1)/2) := by omega
        refine ⟨q*((3^j+1)/2), ?_, ?_⟩
        · rw [Int.mul_emod, hq, show ((3:Int)^j+1)/2%2=1 by omega]; decide
        · conv => lhs; rw [extra]
          rw [Int.pow_succ]; ac_rfl

theorem valuation (i : Nat) (pos : 0<i) :
    v₂ ((3:Int)^i-1) = if i%2=1 then 1 else 2+v₂ (i:Int) := by
  obtain ⟨q,hq,e⟩ := odd_factor i pos
  rw [e,val_factored _ _ hq]
  rfl

theorem exact_dvd (i : Nat) (pos : 0<i) :
    (2:Int)^(s i) ∣ 3^i-1 ∧ ¬ (2:Int)^(s i+1) ∣ 3^i-1 := by
  obtain ⟨q,hq,e⟩ := odd_factor i pos
  refine ⟨⟨q,e⟩,?_⟩
  rw [e,Int.pow_succ,Int.mul_dvd_mul_iff_left (Int.pow_ne_zero (by decide : (2:Int)≠0))]
  omega

private theorem coeff_ne (i : Nat) (pos : 0<i) : (3:Int)^i-1 ≠ 0 := by
  obtain ⟨q,hq,e⟩ := odd_factor i pos
  rw [e]
  exact Int.mul_ne_zero (Int.pow_ne_zero (by decide : (2:Int)≠0)) (by omega : q≠0)

-- Count representatives 0 ≤ u < 2^n, for arbitrary integer intercept b.
theorem exact_count (i n : Nat) (pos : 0<i) (b : Int) :
    solutions ((3:Int)^i-1) b n =
      if (2:Int)^min n (s i) ∣ b then 2^min n (s i) else 0 := by
  have hv : v₂ ((3:Int)^i-1) = s i := valuation i pos
  rw [solution_count _ _ (coeff_ne i pos) n, hv]

theorem count_bound (i n : Nat) (pos : 0<i) (b : Int) :
    solutions ((3:Int)^i-1) b n ≤ 2^min n (s i) := by
  rw [exact_count i n pos b]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem odd_slope_bound (i n : Nat) (pos : 0<i) (b x₀ a : Int) (ha : a%2=1) :
    ((List.range (2^n)).filter (fun u : Nat =>
        decide ((2:Int)^n ∣ ((3:Int)^i-1)*(x₀+a*u)+b))).length ≤ 2^min n (s i) := by
  have hv : v₂ ((3:Int)^i-1) = s i := valuation i pos
  rw [odd_slope _ _ _ _ (coeff_ne i pos) ha n, hv]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

end R370ValuationThree
