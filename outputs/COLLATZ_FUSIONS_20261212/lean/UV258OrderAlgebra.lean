import OrderBalanceAlgebra

/-! Exact rational estimates for UV258. These statements concern counts and
scales only; a physical checkpoint, its ternary source, and its history must
be supplied by the separate integration module. All natural count balances
are written additively, avoiding truncated subtraction. -/
set_option Elab.async false
namespace CollatzBandExit

theorem uv258_allowance_product {G R k : ℕ} (h : 8*R ≤ G+k) :
    (27/32 : ℚ)^G * (128/33 : ℚ)^R ≤ (32/27 : ℚ)^k := by
  have hbalanced := order_balanced_product_le_one (G := G+k) (R := R) h
  have hfactor : (27/32 : ℚ)^(G+k)*(128/33 : ℚ)^R =
      ((27/32 : ℚ)^G*(128/33 : ℚ)^R)*(27/32 : ℚ)^k := by
    rw [pow_add]
    ring
  have hinverse : (27/32 : ℚ)^k*(32/27 : ℚ)^k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (27/32 : ℚ)^G*(128/33 : ℚ)^R =
        ((27/32 : ℚ)^(G+k)*(128/33 : ℚ)^R)*(32/27 : ℚ)^k := by
      rw [hfactor, mul_assoc, hinverse, mul_one]
    _ ≤ 1*(32/27 : ℚ)^k :=
      mul_le_mul_of_nonneg_right hbalanced (by positivity)
    _ = (32/27 : ℚ)^k := one_mul _

theorem uv258_scale_growth {s : ℕ} (hs : 1 ≤ s) :
    (32/27 : ℚ)^(2*s+2) <
      (2/3 : ℚ)*(3 : ℚ)^s/(2 : ℚ)^(s-1) := by
  have hbase : (32/27 : ℚ)^4 < 2 := by norm_num
  have hstep : (32/27 : ℚ)^2 ≤ (3/2 : ℚ) := by norm_num
  have hpowers : ∀ t : ℕ, ((32/27 : ℚ)^2)^t ≤ (3/2 : ℚ)^t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      calc
        ((32/27 : ℚ)^2)^(t+1) =
            ((32/27 : ℚ)^2)^t*(32/27 : ℚ)^2 := pow_succ _ _
        _ ≤ (3/2 : ℚ)^t*(3/2 : ℚ) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (3/2 : ℚ)^(t+1) := (pow_succ _ _).symm
  have hexp : s = (s-1)+1 := by omega
  have hthree : (3 : ℚ)^s = (3 : ℚ)^(s-1)*3 := by
    conv_lhs => rw [hexp, pow_succ]
  calc
    (32/27 : ℚ)^(2*s+2) =
        (32/27 : ℚ)^4*((32/27 : ℚ)^2)^(s-1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ (32/27 : ℚ)^4*(3/2 : ℚ)^(s-1) :=
      mul_le_mul_of_nonneg_left (hpowers (s-1)) (by positivity)
    _ < 2*(3/2 : ℚ)^(s-1) :=
      mul_lt_mul_of_pos_right hbase (by positivity)
    _ = (2/3 : ℚ)*(3 : ℚ)^s/(2 : ℚ)^(s-1) := by
      rw [div_pow, hthree]
      ring

end CollatzBandExit
