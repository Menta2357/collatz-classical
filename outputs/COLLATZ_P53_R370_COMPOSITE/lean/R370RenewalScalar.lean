import R370MeetingRoute

namespace R370RenewalScalar

-- qNext and aliveNext are unconditional, so a timeout can never be
-- renormalized into a new surviving population.
theorem large_drift (Q J qNext aliveNext : ℚ)
    (hQ : (3300000:ℚ)<Q) (hJ : 0≤J)
    (hq : qNext≤(99:ℚ)/100*Q+31921) (ha : aliveNext≤1) :
    qNext+J*aliveNext+1 ≤ Q+J := by
  have h := mul_le_mul_of_nonneg_left ha hJ
  linarith

theorem small_drift (Q J A p qNext aliveNext : ℚ)
    (hJ : 0≤J) (hprice : A+1≤J*p)
    (hq : qNext≤Q+A) (ha : aliveNext≤1-p) :
    qNext+J*aliveNext+1≤Q+J := by
  have h := mul_le_mul_of_nonneg_left ha hJ
  have hh : J*(1-p)=J-J*p := by ring
  rw [hh] at h
  linarith

-- Sequence-level telescoping. F, A, L are total expectations / masses
-- of the original cohort, not conditional values on survivors.
theorem live_telescope (F A : Nat→ℚ)
    (hA : ∀j,A (j+1)≤A j)
    (hstep : ∀j,F (j+1)+A j≤F j)
    (k : Nat) :
    F k+(k:ℚ)*A k≤F 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (0:ℚ)≤k := by positivity
    have hm := mul_le_mul_of_nonneg_left (hA k) hk
    have hb := hstep k
    have ha := hA k
    push_cast
    linarith

theorem live_bound (F A : Nat→ℚ)
    (hF : ∀j,0≤F j)
    (hA : ∀j,A (j+1)≤A j)
    (hstep : ∀j,F (j+1)+A j≤F j)
    (k : Nat) (hk : 0<k) :
    A k≤F 0/(k:ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast hk : (0:ℚ)<k)).mpr
  have h := live_telescope F A hA hstep k
  have hn := hF k
  rw [mul_comm]
  linarith

theorem timeout_bound (lost : Nat→ℚ) (δ : ℚ)
    (hstep : ∀j,lost (j+1)≤lost j+δ) (k : Nat) :
    lost k≤lost 0+(k:ℚ)*δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep k
    push_cast
    linarith

theorem defect_bound (F A lost : Nat→ℚ) (J L M : ℚ)
    (hF : ∀j,0≤F j)
    (hA : ∀j,A (j+1)≤A j)
    (hstep : ∀j,F (j+1)+A j≤F j)
    (hlost : ∀j,lost (j+1)≤lost j+11*L/M)
    (hF0 : F 0≤31925+J) (hlost0 : lost 0≤44/M)
    (k : Nat) (hk : 0<k) :
    A k+lost k≤(31925+J)/(k:ℚ)+(44+11*(k:ℚ)*L)/M := by
  have hab := live_bound F A hF hA hstep k hk
  have hpos : (0:ℚ)<k := by exact_mod_cast hk
  have hq := div_le_div_of_nonneg_right hF0 hpos.le
  have ht := timeout_bound lost (11*L/M) hlost k
  have hh : 44/M+(k:ℚ)*(11*L/M)=(44+11*(k:ℚ)*L)/M := by ring
  linarith

-- No concrete huge J or 2^L is evaluated. This is the numerical gate for
-- arbitrary positive p and thresholds; the physical prefix-tree realization
-- is a separate theorem.
theorem arbitrary_defect (F A lost : Nat→ℚ) (J L M ε : ℚ)
    (hF : ∀j,0≤F j)
    (hA : ∀j,A (j+1)≤A j)
    (hstep : ∀j,F (j+1)+A j≤F j)
    (hlost : ∀j,lost (j+1)≤lost j+11*L/M)
    (hF0 : F 0≤31925+J) (hlost0 : lost 0≤44/M)
    (k : Nat) (hk : 0<k) (hM : 0<M)
    (hkbig : 2*(31925+J)<ε*(k:ℚ))
    (hMbig : 2*(44+11*(k:ℚ)*L)<ε*M) :
    A k+lost k<ε := by
  have h := defect_bound F A lost J L M hF hA hstep hlost hF0 hlost0 k hk
  have hp : (0:ℚ)<k := by exact_mod_cast hk
  have h1 : (31925+J)/(k:ℚ)<ε/2 := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  have h2 : (44+11*(k:ℚ)*L)/M<ε/2 := by
    apply (div_lt_iff₀ hM).mpr
    linarith
  linarith

end R370RenewalScalar
