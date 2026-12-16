import P53ThreeAJoin

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals

set_option maxHeartbeats 3000000

theorem paySide (n : Nat) (need : P53Weighted.Need (y n))
    (ih : IH (y n)) : Transfer (side n) := by
  by_cases h27 : n%27=2
  · rcases coverE n h27 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · have eqA : y n=8875+2985984*(n/729) := by unfold y; omega
      have eqB : side n=4437+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F00Transfer (n/729) ih
    · have eqA : y n=340651+2985984*(n/729) := by unfold y; omega
      have eqB : side n=170325+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F01Transfer (n/729) ih
    · have eqA : y n=672427+2985984*(n/729) := by unfold y; omega
      have eqB : side n=336213+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F02Transfer (n/729) ih
    · have eqA : y n=1004203+2985984*(n/729) := by unfold y; omega
      have eqB : side n=502101+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F03Transfer (n/729) ih
    · have eqA : y n=1335979+2985984*(n/729) := by unfold y; omega
      have eqB : side n=667989+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F04Transfer (n/729) ih
    · have eqA : y n=1667755+2985984*(n/729) := by unfold y; omega
      have eqB : side n=833877+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F05Transfer (n/729) ih
    · have eqA : y n=1999531+2985984*(n/729) := by unfold y; omega
      have eqB : side n=999765+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F06Transfer (n/729) ih
    · have eqA : y n=2331307+2985984*(n/729) := by unfold y; omega
      have eqB : side n=1165653+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F07Transfer (n/729) ih
    · have eqA : y n=2663083+2985984*(n/729) := by unfold y; omega
      have eqB : side n=1331541+1492992*(n/729) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F08Transfer (n/729) ih
    · have eqA : y n=119467+331776*(n/81) := by unfold y; omega
      have eqB : side n=59733+165888*(n/81) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F09Transfer (n/81) ih
    · have eqA : y n=230059+331776*(n/81) := by unfold y; omega
      have eqB : side n=115029+165888*(n/81) := by unfold side; omega
      rw [eqA] at ih
      rw [eqB]
      exact F10Transfer (n/81) ih
  · have el : Eligible0 (y n) := need.1.1.1.2.1
    have h3 : n%3≠0 := by
      intro h
      apply el.1
      have heq : (y n+1)%3=0 := by unfold y; omega
      exact Nat.dvd_of_mod_eq_zero heq
    have safe := sideSafe n h3 h27
    exact pay ih safe (downRightSide n safe)

end P53Three
