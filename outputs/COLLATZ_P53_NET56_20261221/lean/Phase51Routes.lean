import Phase51Sources

namespace Phase51Routes
open CollatzCharacterBridge.CoberturaInverted
open Phase51RouteBooks
open Phase51Sources
open Phase51Adapter (Rest51)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Four retained sources, all paid in the forward direction. -/
theorem transferR0 (rest : Rest51) (u : Nat) : Transfer (r0_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r0_p0 u) (r0_p1 u)).mp hx
  have h2 := (Phase51Adapter.pay rest (r0_source1 u)) h1
  have h3 := (P53Three.meeting (r0_p2 u) (r0_p3 u)).mp h2
  have h4 := (Phase51Adapter.pay rest (r0_source2 u)) h3
  have h5 := (P53Three.meeting (r0_p4 u) (r0_p5 u)).mp h4
  have h6 := (Phase51Adapter.pay rest (r0_source3 u)) h5
  have h7 := (P53Three.meeting (r0_p6 u) (r0_p7 u)).mp h6
  have h8 := (Phase51Adapter.pay rest (r0_source4 u)) h7
  exact (P53Three.meeting (r0_p8 u) (r0_p9 u)).mp h8

/-- Six retained sources for the second admitted congruence class. -/
theorem transferR2 (rest : Rest51) (u : Nat) : Transfer (r2_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r2_p0 u) (r2_p1 u)).mp hx
  have h2 := (Phase51Adapter.pay rest (r2_source1 u)) h1
  have h3 := (P53Three.meeting (r2_p2 u) (r2_p3 u)).mp h2
  have h4 := (Phase51Adapter.pay rest (r2_source2 u)) h3
  have h5 := (P53Three.meeting (r2_p4 u) (r2_p5 u)).mp h4
  have h6 := (Phase51Adapter.pay rest (r2_source3 u)) h5
  have h7 := (P53Three.meeting (r2_p6 u) (r2_p7 u)).mp h6
  have h8 := (Phase51Adapter.pay rest (r2_source4 u)) h7
  have h9 := (P53Three.meeting (r2_p8 u) (r2_p9 u)).mp h8
  have h10 := (Phase51Adapter.pay rest (r2_source5 u)) h9
  have h11 := (P53Three.meeting (r2_p10 u) (r2_p11 u)).mp h10
  have h12 := (Phase51Adapter.pay rest (r2_source6 u)) h11
  exact (P53Three.meeting (r2_p12 u) (r2_p13 u)).mp h12

/-- A live phase-51 index has only the two congruence classes above. -/
theorem selector (rest : Rest51) : Phase51Adapter.Selector := by
  intro i hl _ _ _ hp
  let t := i/2048
  have hi : i=51+2048*t := by dsimp [t]; omega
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

theorem remaining_iff_rest :
    CollatzResidualBase0Rank0P53R23Even.Remaining0 ↔ Rest51 :=
  Phase51Adapter.remaining_iff_rest selector

theorem convergence_iff_rest :
    (∀ n : Nat, 0<n → Converges n) ↔ Rest51 :=
  Phase51Adapter.convergence_iff_rest selector

end Phase51Routes
