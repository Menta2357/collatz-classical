import Phase1569Sources

namespace Phase1569Routes
open CollatzCharacterBridge.CoberturaInverted
open Phase1569RouteBooks
open Phase1569Sources
open Phase1569Adapter (Rest1569)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- 4 retained sources, all paid in the forward direction. -/
theorem transferR0 (rest : Rest1569) (u : Nat) : Transfer (r0_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r0_p0 u) (r0_p1 u)).mp hx
  have h2 := (Phase1569Adapter.pay rest (r0_source1 u)) h1
  have h3 := (P53Three.meeting (r0_p2 u) (r0_p3 u)).mp h2
  have h4 := (Phase1569Adapter.pay rest (r0_source2 u)) h3
  have h5 := (P53Three.meeting (r0_p4 u) (r0_p5 u)).mp h4
  have h6 := (Phase1569Adapter.pay rest (r0_source3 u)) h5
  have h7 := (P53Three.meeting (r0_p6 u) (r0_p7 u)).mp h6
  have h8 := (Phase1569Adapter.pay rest (r0_source4 u)) h7
  exact (P53Three.meeting (r0_p8 u) (r0_p9 u)).mp h8

/-- 14 retained sources, all paid in the forward direction. -/
theorem transferR2 (rest : Rest1569) (u : Nat) : Transfer (r2_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r2_p0 u) (r2_p1 u)).mp hx
  have h2 := (Phase1569Adapter.pay rest (r2_source1 u)) h1
  have h3 := (P53Three.meeting (r2_p2 u) (r2_p3 u)).mp h2
  have h4 := (Phase1569Adapter.pay rest (r2_source2 u)) h3
  have h5 := (P53Three.meeting (r2_p4 u) (r2_p5 u)).mp h4
  have h6 := (Phase1569Adapter.pay rest (r2_source3 u)) h5
  have h7 := (P53Three.meeting (r2_p6 u) (r2_p7 u)).mp h6
  have h8 := (Phase1569Adapter.pay rest (r2_source4 u)) h7
  have h9 := (P53Three.meeting (r2_p8 u) (r2_p9 u)).mp h8
  have h10 := (Phase1569Adapter.pay rest (r2_source5 u)) h9
  have h11 := (P53Three.meeting (r2_p10 u) (r2_p11 u)).mp h10
  have h12 := (Phase1569Adapter.pay rest (r2_source6 u)) h11
  have h13 := (P53Three.meeting (r2_p12 u) (r2_p13 u)).mp h12
  have h14 := (Phase1569Adapter.pay rest (r2_source7 u)) h13
  have h15 := (P53Three.meeting (r2_p14 u) (r2_p15 u)).mp h14
  have h16 := (Phase1569Adapter.pay rest (r2_source8 u)) h15
  have h17 := (P53Three.meeting (r2_p16 u) (r2_p17 u)).mp h16
  have h18 := (Phase1569Adapter.pay rest (r2_source9 u)) h17
  have h19 := (P53Three.meeting (r2_p18 u) (r2_p19 u)).mp h18
  have h20 := (Phase1569Adapter.pay rest (r2_source10 u)) h19
  have h21 := (P53Three.meeting (r2_p20 u) (r2_p21 u)).mp h20
  have h22 := (Phase1569Adapter.pay rest (r2_source11 u)) h21
  have h23 := (P53Three.meeting (r2_p22 u) (r2_p23 u)).mp h22
  have h24 := (Phase1569Adapter.pay rest (r2_source12 u)) h23
  have h25 := (P53Three.meeting (r2_p24 u) (r2_p25 u)).mp h24
  have h26 := (Phase1569Adapter.pay rest (r2_source13 u)) h25
  have h27 := (P53Three.meeting (r2_p26 u) (r2_p27 u)).mp h26
  have h28 := (Phase1569Adapter.pay rest (r2_source14 u)) h27
  exact (P53Three.meeting (r2_p28 u) (r2_p29 u)).mp h28

/-- Eligible0 rules out the third congruence class of a live phase-1569 index. -/
theorem selector (rest : Rest1569) : Phase1569Adapter.Selector := by
  intro i hl _ _ hp
  let t := i/2048
  have hi : i=1569+2048*t := by dsimp [t]; omega
  by_cases h0 : t%3=0
  · have eq : t=3*(t/3) := by omega
    have h : i=r0_a (t/3) := by unfold r0_a; omega
    rw [h]
    exact transferR0 rest (t/3)
  by_cases h2 : t%3=2
  · have eq : t=2+3*(t/3) := by omega
    have h : i=r2_a (t/3) := by unfold r2_a; omega
    rw [h]
    exact transferR2 rest (t/3)
  have hneed : P53Weighted.Need i := ((P53Local521.liveSpec i).mp hl.1).1
  have hadmitted : A11OrderedRestoration.Admitted i := hneed.1.1
  have hprior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := hadmitted.1
  have helig : VecinosResiduals.Eligible0 i := hprior.2.1
  have noThree : ¬3 ∣ i+1 := helig.1
  have divThree : 3 ∣ i+1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  exact False.elim (noThree divThree)

theorem rest51_iff_rest1569 :
    Phase51Adapter.Rest51 ↔ Rest1569 :=
  Phase1569Adapter.rest51_iff_rest1569 selector

theorem remaining_iff_rest1569 :
    CollatzResidualBase0Rank0P53Phase51Total.Remaining0 ↔ Rest1569 :=
  Phase1569Adapter.remaining_iff_rest1569 selector

theorem convergence_iff_rest1569 :
    (∀ n : Nat, 0<n → Converges n) ↔ Rest1569 :=
  Phase1569Adapter.convergence_iff_rest1569 selector

theorem sourceZ (rest : Rest1569) (w : Nat) :
    Transfer (R23Label205Closure.z w) := by
  have eq : R23Label205Closure.z w = r2_a (2047039+10077696*w) := by
    unfold R23Label205Closure.z r2_a
    omega
  rw [eq]
  exact transferR2 rest (2047039+10077696*w)

theorem freshZ (w : Nat) :
    P53Balance.Live (R23Label205Closure.z w) ∧
    ¬R107Adaptive.Added135 (R23Label205Closure.z w) ∧
    (R23Label205Closure.z w)%2048≠51 ∧
    (R23Label205Closure.z w)%2048=1569 := by
  refine ⟨R23Label205Closure.liveZ w,?_,?_,?_⟩
  · intro h
    have hp := Dual51.addedPhase h
    unfold R23Label205Closure.z at hp
    omega
  · unfold R23Label205Closure.z
    omega
  · unfold R23Label205Closure.z
    omega

end Phase1569Routes
