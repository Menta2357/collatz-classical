import LowBandCapture
import UV241FusionIntegration

set_option Elab.async false
namespace CollatzBandExit

private theorem half_reentry_exact_valuation {x a y : ℕ}
    (hf : 3*x+1=2^a*y) (hy : y%2=1) : padicValNat 2 (3*x+1)=a := by
  have hn : y ≠ 0 := by omega
  have hv : padicValNat 2 y = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf, padicValNat.mul (by positivity) hn, padicValNat.prime_pow, hv, Nat.add_zero]

/-- The smaller ancestor of the old121 source, with its own exact first bit. -/
theorem half1113_ancestor (q : ℕ) :
    step (64*q+39)=96*q+59 ∧ valuation (64*q+39) 0=1 := by
  constructor
  · apply step_eq_of_odd_factor (k:=1)
    · ring
    · omega
  · change padicValNat 2 (3*(64*q+39)+1)=1
    apply half_reentry_exact_valuation (y:=96*q+59)
    · ring
    · omega

theorem half1113_real_word (q : ℕ) :
    valuation (64*q+39) 0=1 ∧ valuation (64*q+39) 1=1 ∧
    valuation (64*q+39) 2=2 ∧ valuation (64*q+39) 3=1 := by
  have hs := half1113_ancestor q
  have hw := lowBand_macro42_encounter_chart q
  refine ⟨hs.2, ?_, ?_, ?_⟩
  · have hv := valuation_shift (64*q+39) 1 0
    simp only [orbit_succ, orbit_zero, hs.1, Nat.add_zero] at hv
    exact hv.trans hw.2.2.1
  · have hv := valuation_shift (64*q+39) 1 1
    norm_num only [Nat.reduceAdd, orbit_succ, orbit_zero, hs.1] at hv
    exact hv.trans hw.2.2.2.1
  · have hv := valuation_shift (64*q+39) 1 2
    norm_num only [Nat.reduceAdd, orbit_succ, orbit_zero, hs.1] at hv
    exact hv.trans hw.2.2.2.2

theorem half1113_real_encounter (q : ℕ) :
    orbit (64*q+39) 4=orbit (128*q+79) 4 ∧
      orbit (64*q+39) 4=162*q+101 := by
  have hs := (half1113_ancestor q).1
  have hc := lowBand_macro42_encounter_chart q
  have hh : orbit (64*q+39) 4=162*q+101 := by
    rw [show (4:ℕ)=1+3 by omega, orbit_shift]
    simpa only [orbit_succ, orbit_zero, hs] using hc.2.1
  exact ⟨hh.trans hc.1.symm, hh⟩

theorem half1113_dominates_121 (q : ℕ) :
    64*q+39<96*q+59 := by omega

theorem half1113_original_guard {N p w : ℕ}
    (hsource : 2*w+1=orbit N p) : w<N ↔ orbit N p<2*N+1 := by omega

theorem half1113_historical_guard {N p w : ℕ}
    (hsource : 2*w+1=orbit N p) :
    w<N ↔ (N:ℚ)+additiveCost N p<(2*(N:ℚ)+1)*ratio N p := by
  rw [half1113_original_guard hsource]
  have hg := ratio_pos N p
  have hid := weighted_identity N p
  change ratio N p*(orbit N p:ℚ)=(N:ℚ)+additiveCost N p at hid
  constructor
  · intro h
    have hh : (orbit N p:ℚ)<2*(N:ℚ)+1 := by exact_mod_cast h
    nlinarith
  · intro h
    have hh : (orbit N p:ℚ)<2*(N:ℚ)+1 := by nlinarith
    exact_mod_cast hh

/-- A larger useful height range, obtained by changing the SOURCE.
No universal occurrence of the word or the guard is asserted. -/
theorem half1113_smaller_source_exit {N p : ℕ}
    (h0 : valuation N p=1) (h1 : valuation N (p+1)=1)
    (h2 : valuation N (p+2)=1) (h3 : valuation N (p+3)=3)
    (hheight : orbit N p<2*N+1) : smallerSourceExit N := by
  have v0 : valuation (orbit N p) 0=1 := by simpa [valuation_shift] using h0
  have v1 : valuation (orbit N p) 1=1 := by simpa [valuation_shift] using h1
  have v2 : valuation (orbit N p) 2=1 := by simpa [valuation_shift] using h2
  have v3 : valuation (orbit N p) 3=3 := by simpa [valuation_shift] using h3
  obtain ⟨q,hq⟩ := lowBand_macro42_shape v0 v1 v2 v3
  refine ⟨64*q+39,p+4,4,by omega,by omega,?_,?_⟩
  · rw [hq] at hheight
    omega
  · rw [orbit_shift,hq]
    exact (half1113_real_encounter q).1.symm

theorem half1113_reaches_one_of_smaller {N p : ℕ}
    (hsmaller : ∀ a<N, 0<a → a%2=1 → reachesOne a)
    (h0 : valuation N p=1) (h1 : valuation N (p+1)=1)
    (h2 : valuation N (p+2)=1) (h3 : valuation N (p+3)=3)
    (hheight : orbit N p<2*N+1) : reachesOne N :=
  reaches_one_of_smaller_source_exit hsmaller
    (half1113_smaller_source_exit h0 h1 h2 h3 hheight)

theorem minimal_failure_forbids_half1113 {N p : ℕ}
    (hsmaller : ∀ a<N, 0<a → a%2=1 → reachesOne a) (hfail : ¬ reachesOne N)
    (h0 : valuation N p=1) (h1 : valuation N (p+1)=1)
    (h2 : valuation N (p+2)=1) (h3 : valuation N (p+3)=3) :
    2*N+1≤orbit N p := by
  by_contra hh
  exact minimal_failure_forbids_exits hsmaller hfail
    (half1113_smaller_source_exit h0 h1 h2 h3 (by omega))

/-- The old height gate genuinely fails at this actual checkpoint. -/
theorem half1113_example223 :
    orbit 223 1=335 ∧ 223≤251 ∧ 167<(223:ℕ) ∧
      orbit 223 5=425 ∧ orbit 167 4=425 := by
  have hs : step 223=335 := by
    apply step_eq_of_odd_factor (k:=1) <;> norm_num
  have hc := half1113_real_encounter 2
  have ho := (lowBand_macro42_encounter_chart 2).1
  norm_num at hc ho
  refine ⟨hs,by norm_num,by norm_num,?_,hc.2⟩
  rw [show (5:ℕ)=1+4 by omega,orbit_shift]
  simpa only [orbit_succ,orbit_zero,hs] using ho

theorem half1113_example3399 :
    orbit 3399 8=orbit 2151 4 ∧ 2151<(3227:ℕ) ∧ 3227<(3399:ℕ) := by
  have ho := lowBand_example3399
  have hc := (half1113_real_encounter 33).2
  norm_num at hc
  exact ⟨ho.1.trans hc.symm,by norm_num,by norm_num⟩

end CollatzBandExit
