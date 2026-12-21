import MultiPhaseSources

namespace MultiPhaseRoutes
open CollatzCharacterBridge.CoberturaInverted
open MultiPhaseBooks
open MultiPhaseSources
open MultiPhase523 (RestBlock Block)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Indexed unions are paid against the one exterior outside the WHOLE union. -/
theorem indexedUnion {ι : Type} (B : ι → Nat → Prop)
    (payEach : ∀ k : ι, MultiPhase523.Rest (fun i => ∃ j, B j i) →
      MultiPhase523.Pays (B k)) :
    CollatzResidualBase0Rank0P53Phase1569.Remaining0 ↔
      MultiPhase523.Rest (fun i => ∃ j, B j i) := by
  apply MultiPhase523.simultaneous
  intro rest i hl ha h51 h1569 hit
  obtain ⟨k,hk⟩ := hit
  exact payEach k rest i hl ha h51 h1569 hk

/-- 5 sources, all paid against the same four-phase exterior. -/
theorem transferR2041 (rest : RestBlock) (u : Nat) : Transfer (r2041_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r2041_p0 u) (r2041_p1 u)).mp hx
  have h2 := (MultiPhase523.pay rest (r2041_source1 u)) h1
  have h3 := (P53Three.meeting (r2041_p2 u) (r2041_p3 u)).mp h2
  have h4 := (MultiPhase523.pay rest (r2041_source2 u)) h3
  have h5 := (P53Three.meeting (r2041_p4 u) (r2041_p5 u)).mp h4
  have h6 := (MultiPhase523.pay rest (r2041_source3 u)) h5
  have h7 := (P53Three.meeting (r2041_p6 u) (r2041_p7 u)).mp h6
  have h8 := (MultiPhase523.pay rest (r2041_source4 u)) h7
  have h9 := (P53Three.meeting (r2041_p8 u) (r2041_p9 u)).mp h8
  have h10 := (MultiPhase523.pay rest (r2041_source5 u)) h9
  exact (P53Three.meeting (r2041_p10 u) (r2041_p11 u)).mp h10

/-- 6 sources, all paid against the same four-phase exterior. -/
theorem transferR555 (rest : RestBlock) (u : Nat) : Transfer (r555_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r555_p0 u) (r555_p1 u)).mp hx
  have h2 := (MultiPhase523.pay rest (r555_source1 u)) h1
  have h3 := (P53Three.meeting (r555_p2 u) (r555_p3 u)).mp h2
  have h4 := (MultiPhase523.pay rest (r555_source2 u)) h3
  have h5 := (P53Three.meeting (r555_p4 u) (r555_p5 u)).mp h4
  have h6 := (MultiPhase523.pay rest (r555_source3 u)) h5
  have h7 := (P53Three.meeting (r555_p6 u) (r555_p7 u)).mp h6
  have h8 := (MultiPhase523.pay rest (r555_source4 u)) h7
  have h9 := (P53Three.meeting (r555_p8 u) (r555_p9 u)).mp h8
  have h10 := (MultiPhase523.pay rest (r555_source5 u)) h9
  have h11 := (P53Three.meeting (r555_p10 u) (r555_p11 u)).mp h10
  have h12 := (MultiPhase523.pay rest (r555_source6 u)) h11
  exact (P53Three.meeting (r555_p12 u) (r555_p13 u)).mp h12

/-- 3 sources, all paid against the same four-phase exterior. -/
theorem transferR1239A (rest : RestBlock) (u : Nat) : Transfer (r1239a_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r1239a_p0 u) (r1239a_p1 u)).mp hx
  have h2 := (MultiPhase523.pay rest (r1239a_source1 u)) h1
  have h3 := (P53Three.meeting (r1239a_p2 u) (r1239a_p3 u)).mp h2
  have h4 := (MultiPhase523.pay rest (r1239a_source2 u)) h3
  have h5 := (P53Three.meeting (r1239a_p4 u) (r1239a_p5 u)).mp h4
  have h6 := (MultiPhase523.pay rest (r1239a_source3 u)) h5
  exact (P53Three.meeting (r1239a_p6 u) (r1239a_p7 u)).mp h6

/-- 4 sources, all paid against the same four-phase exterior. -/
theorem transferR1239B (rest : RestBlock) (u : Nat) : Transfer (r1239b_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r1239b_p0 u) (r1239b_p1 u)).mp hx
  have h2 := (MultiPhase523.pay rest (r1239b_source1 u)) h1
  have h3 := (P53Three.meeting (r1239b_p2 u) (r1239b_p3 u)).mp h2
  have h4 := (MultiPhase523.pay rest (r1239b_source2 u)) h3
  have h5 := (P53Three.meeting (r1239b_p4 u) (r1239b_p5 u)).mp h4
  have h6 := (MultiPhase523.pay rest (r1239b_source3 u)) h5
  have h7 := (P53Three.meeting (r1239b_p6 u) (r1239b_p7 u)).mp h6
  have h8 := (MultiPhase523.pay rest (r1239b_source4 u)) h7
  exact (P53Three.meeting (r1239b_p8 u) (r1239b_p9 u)).mp h8

/-- 4 sources, all paid against the same four-phase exterior. -/
theorem transferR405A (rest : RestBlock) (u : Nat) : Transfer (r405a_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r405a_p0 u) (r405a_p1 u)).mp hx
  have h2 := (MultiPhase523.pay rest (r405a_source1 u)) h1
  have h3 := (P53Three.meeting (r405a_p2 u) (r405a_p3 u)).mp h2
  have h4 := (MultiPhase523.pay rest (r405a_source2 u)) h3
  have h5 := (P53Three.meeting (r405a_p4 u) (r405a_p5 u)).mp h4
  have h6 := (MultiPhase523.pay rest (r405a_source3 u)) h5
  have h7 := (P53Three.meeting (r405a_p6 u) (r405a_p7 u)).mp h6
  have h8 := (MultiPhase523.pay rest (r405a_source4 u)) h7
  exact (P53Three.meeting (r405a_p8 u) (r405a_p9 u)).mp h8

/-- 5 sources, all paid against the same four-phase exterior. -/
theorem transferR405B (rest : RestBlock) (u : Nat) : Transfer (r405b_a u) := by
  intro hx
  have h1 := (P53Three.meeting (r405b_p0 u) (r405b_p1 u)).mp hx
  have h2 := (MultiPhase523.pay rest (r405b_source1 u)) h1
  have h3 := (P53Three.meeting (r405b_p2 u) (r405b_p3 u)).mp h2
  have h4 := (MultiPhase523.pay rest (r405b_source2 u)) h3
  have h5 := (P53Three.meeting (r405b_p4 u) (r405b_p5 u)).mp h4
  have h6 := (MultiPhase523.pay rest (r405b_source3 u)) h5
  have h7 := (P53Three.meeting (r405b_p6 u) (r405b_p7 u)).mp h6
  have h8 := (MultiPhase523.pay rest (r405b_source4 u)) h7
  have h9 := (P53Three.meeting (r405b_p8 u) (r405b_p9 u)).mp h8
  have h10 := (MultiPhase523.pay rest (r405b_source5 u)) h9
  exact (P53Three.meeting (r405b_p10 u) (r405b_p11 u)).mp h10

private theorem noThreeOfLive {i : Nat} (hl : P53Balance.Live i) :
    ¬3 ∣ i+1 := by
  have hneed : P53Weighted.Need i := ((P53Local521.liveSpec i).mp hl.1).1
  have hadmitted : A11OrderedRestoration.Admitted i := hneed.1.1
  have hprior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := hadmitted.1
  have helig : VecinosResiduals.Eligible0 i := hprior.2.1
  exact helig.1

/-- One producer pays all four phases from the same simultaneously reduced exterior. -/
theorem payBlock (rest : RestBlock) : MultiPhase523.Pays Block := by
  intro i hl _ _ _ hit
  rcases hit with h2041 | h555 | h1239 | h405
  · have eq : i=r2041_a (i/2048) := by unfold r2041_a; omega
    rw [eq]
    exact transferR2041 rest (i/2048)
  · have eq : i=r555_a (i/2048) := by unfold r555_a; omega
    rw [eq]
    exact transferR555 rest (i/2048)
  · let t := i/2048
    have hi : i=1239+2048*t := by dsimp [t]; omega
    by_cases h0 : t%3=0
    · have eq : t=3*(t/3) := by omega
      have target : i=r1239a_a (t/3) := by unfold r1239a_a; omega
      rw [target]
      exact transferR1239A rest (t/3)
    by_cases h2 : t%3=2
    · have eq : t=2+3*(t/3) := by omega
      have target : i=r1239b_a (t/3) := by unfold r1239b_a; omega
      rw [target]
      exact transferR1239B rest (t/3)
    have noThree := noThreeOfLive hl
    have divThree : 3 ∣ i+1 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    exact False.elim (noThree divThree)
  · let t := i/2048
    have hi : i=405+2048*t := by dsimp [t]; omega
    by_cases h0 : t%3=0
    · have eq : t=3*(t/3) := by omega
      have target : i=r405a_a (t/3) := by unfold r405a_a; omega
      rw [target]
      exact transferR405A rest (t/3)
    by_cases h2 : t%3=2
    · have eq : t=2+3*(t/3) := by omega
      have target : i=r405b_a (t/3) := by unfold r405b_a; omega
      rw [target]
      exact transferR405B rest (t/3)
    have noThree := noThreeOfLive hl
    have divThree : 3 ∣ i+1 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    exact False.elim (noThree divThree)

theorem remaining_iff_restBlock :
    CollatzResidualBase0Rank0P53Phase1569.Remaining0 ↔ RestBlock :=
  MultiPhase523.simultaneous payBlock

theorem convergence_iff_restBlock :
    (∀ n : Nat, 0<n → Converges n) ↔ RestBlock :=
  MultiPhase523.convergence_iff payBlock

end MultiPhaseRoutes
