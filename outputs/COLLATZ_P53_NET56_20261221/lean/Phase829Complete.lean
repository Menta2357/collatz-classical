import Phase829Routes

namespace Phase829Complete
open CollatzCharacterBridge.CoberturaInverted
open Phase829Books
open Phase829Routes

private theorem noThreeOfLive {i : Nat} (hl : P53Balance.Live i) :
    ¬3 ∣ i+1 := by
  have hneed : P53Weighted.Need i := ((P53Local521.liveSpec i).mp hl.1).1
  have hadmitted : A11OrderedRestoration.Admitted i := hneed.1.1
  have hprior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := hadmitted.1
  have helig : VecinosResiduals.Eligible0 i := hprior.2.1
  exact helig.1

/-- Every live index of phase 829 is paid by the single common exterior. -/
theorem pay829 (rest : Phase829.Rest829) (i : Nat)
    (hl : P53Balance.Live i) (_ : ¬R107Adaptive.Added135 i)
    (_ : i%2048≠51) (_ : i%2048≠1569) (h829 : i%2048=829) :
    Transfer i := by
  let t := i/2048
  have hi : i=829+2048*t := by dsimp [t]; omega
  by_cases h0 : t%3=0
  · have eq : t=3*(t/3) := by omega
    have target : i=r0_a (t/3) := by unfold r0_a; omega
    rw [target]
    exact transfer_r0 rest (t/3)
  by_cases h1 : t%3=1
  · have eq : t=1+3*(t/3) := by omega
    have target : i=r1_a (t/3) := by unfold r1_a; omega
    rw [target]
    exact transfer_r1 rest (t/3)
  have noThree := noThreeOfLive hl
  have divThree : 3 ∣ i+1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  exact False.elim (noThree divThree)

theorem remaining_iff_rest829 :
    CollatzResidualBase0Rank0P53MultiPhase523.Remaining0 ↔ Phase829.Rest829 :=
  ⟨Phase829.restrict,fun rest => Phase829.restore rest (pay829 rest)⟩

theorem convergence_iff_rest829 :
    (∀ n : Nat, 0<n → Converges n) ↔ Phase829.Rest829 :=
  CollatzResidualBase0Rank0P53MultiPhase523.convergence_iff_remaining.trans
    remaining_iff_rest829

end Phase829Complete
