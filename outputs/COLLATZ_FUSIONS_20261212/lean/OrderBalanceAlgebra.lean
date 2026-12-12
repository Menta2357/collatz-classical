import OrderBlockBounds

/-! Pure exact power estimates. G and R are arbitrary natural counts here;
their physical meaning is supplied by the separately constructed schedule. -/
set_option Elab.async false
namespace CollatzBandExit

theorem order_balanced_product_le_one {G R : ℕ} (h : 8*R ≤ G) :
    (27/32 : ℚ)^G * (128/33 : ℚ)^R ≤ 1 := by
  let d := G-8*R
  have hd : G=8*R+d := by omega
  have hbase : (27/32 : ℚ)^8*(128/33 : ℚ) ≤ 1 := by norm_num
  have hpow : ((27/32 : ℚ)^8*(128/33 : ℚ))^R ≤ 1 :=
    pow_le_one₀ (by positivity) hbase
  have hqd : (27/32 : ℚ)^d ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc
    (27/32 : ℚ)^G*(128/33 : ℚ)^R =
        ((27/32 : ℚ)^8*(128/33 : ℚ))^R*(27/32 : ℚ)^d := by
      rw [hd,pow_add,pow_mul,mul_pow]
      ring
    _ ≤ 1 := by
      simpa only [one_mul] using
        mul_le_mul hpow hqd (by positivity : (0:ℚ)≤(27/32:ℚ)^d) (by norm_num : (0:ℚ)≤1)

theorem order_six_surplus_product_lt_one {G R : ℕ} (h : 6+8*R ≤ G) :
    (8/3 : ℚ)*(27/32 : ℚ)^G*(128/33 : ℚ)^R < 1 := by
  have hh : 8*R ≤ G-6 := by omega
  have hbalanced := order_balanced_product_le_one hh
  have hd : G=6+(G-6) := by omega
  have hsmall : (8/3 : ℚ)*(27/32 : ℚ)^6 < 1 := by norm_num
  calc
    (8/3 : ℚ)*(27/32 : ℚ)^G*(128/33 : ℚ)^R =
        ((8/3 : ℚ)*(27/32 : ℚ)^6)*((27/32 : ℚ)^(G-6)*(128/33 : ℚ)^R) := by
      conv_lhs => rw [hd,pow_add]
      ring
    _ ≤ (8/3 : ℚ)*(27/32 : ℚ)^6 := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hbalanced (by positivity : (0:ℚ)≤(8/3:ℚ)*(27/32:ℚ)^6)
    _ < 1 := hsmall

end CollatzBandExit
