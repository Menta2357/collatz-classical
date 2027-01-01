import Dynamics
import DescentBridge
import EpisodeComposition
import PairedWindow

/-!
Residence in the original-seed corridor n <= x and 9*x+8 <= 16*n.
All prefix guards are physical and include intermediate states. A bounded
exit may be upward; no universal occurrence of a downward exit is asserted.
-/
namespace CollatzBandExit

def residenceCorridorAt (n k : ℕ) : Prop :=
  n ≤ orbit n k ∧ 9 * orbit n k + 8 ≤ 16 * n

private theorem residence_nat_factor (n k : ℕ) :
    2 ^ valuation n k * orbit n (k + 1) = 3 * orbit n k + 1 := by
  simpa only [valuation, orbit_succ] using step_factor (orbit n k)

theorem residence_valuation_one_or_two {n k : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hcurrent : residenceCorridorAt n k)
    (hnext : residenceCorridorAt n (k + 1)) :
    valuation n k = 1 ∨ valuation n k = 2 := by
  have hpos := valuation_pos hnodd k
  have hf := residence_nat_factor n k
  by_contra hnot
  have hge : 3 ≤ valuation n k := by omega
  have hpow : (8 : ℕ) ≤ 2 ^ valuation n k := by
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hge
    norm_num at hp
    exact hp
  have hprod : 8 * n ≤ 2 ^ valuation n k * orbit n (k + 1) :=
    Nat.mul_le_mul hpow hnext.1
  have hupper := hcurrent.2
  nlinarith

theorem residence_no_eleven {n k : ℕ}
    (hfirst : residenceCorridorAt n k)
    (hlast : residenceCorridorAt n (k + 2)) :
    ¬ (valuation n k = 1 ∧ valuation n (k + 1) = 1) := by
  rintro ⟨ha, hb⟩
  have hf : 2 * orbit n (k + 1) = 3 * orbit n k + 1 := by
    simpa only [ha, pow_one] using residence_nat_factor n k
  have hs : 2 * orbit n (k + 2) = 3 * orbit n (k + 1) + 1 := by
    simpa only [hb, pow_one, Nat.add_assoc] using residence_nat_factor n (k + 1)
  have hstart := hfirst.1
  have hend := hlast.2
  nlinarith

theorem residence_no_twenty_two {n k : ℕ}
    (hfirst : residenceCorridorAt n k)
    (hlast : residenceCorridorAt n (k + 2)) :
    ¬ (valuation n k = 2 ∧ valuation n (k + 1) = 2) := by
  rintro ⟨ha, hb⟩
  have hf : 4 * orbit n (k + 1) = 3 * orbit n k + 1 := by
    simpa [ha] using residence_nat_factor n k
  have hs : 4 * orbit n (k + 2) = 3 * orbit n (k + 1) + 1 := by
    simpa [hb, Nat.add_assoc] using residence_nat_factor n (k + 1)
  have hstart := hfirst.2
  have hend := hlast.1
  nlinarith

theorem residence_adjacent_valuation_sum {n k : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hzero : residenceCorridorAt n k)
    (hone : residenceCorridorAt n (k + 1))
    (htwo : residenceCorridorAt n (k + 2)) :
    valuation n k + valuation n (k + 1) = 3 := by
  have ha := residence_valuation_one_or_two hn hnodd hzero hone
  have hb := residence_valuation_one_or_two hn hnodd hone htwo
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (residence_no_eleven hzero htwo ⟨ha, hb⟩)
  · omega
  · omega
  · exact False.elim (residence_no_twenty_two hzero htwo ⟨ha, hb⟩)

/-- Starting with valuation one, six confined states would force the exact
five-return word 12121, whose last state exceeds the corridor ceiling. -/
theorem residence_six_states_impossible_of_initial_one {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hstates : ∀ j ≤ 5, residenceCorridorAt n (p + j))
    (ha0 : valuation n p = 1) : False := by
  have h0 : residenceCorridorAt n p := by simpa using hstates 0 (by decide)
  have h1 := hstates 1 (by decide)
  have h2 := hstates 2 (by decide)
  have h3 := hstates 3 (by decide)
  have h4 := hstates 4 (by decide)
  have h5 := hstates 5 (by decide)
  have hv0 := residence_adjacent_valuation_sum hn hnodd h0 h1 h2
  have hv1 : valuation n (p + 1) + valuation n (p + 2) = 3 := by
    simpa only [Nat.add_assoc] using
      residence_adjacent_valuation_sum hn hnodd h1 h2 h3
  have hv2 : valuation n (p + 2) + valuation n (p + 3) = 3 := by
    simpa only [Nat.add_assoc] using
      residence_adjacent_valuation_sum hn hnodd h2 h3 h4
  have hv3 : valuation n (p + 3) + valuation n (p + 4) = 3 := by
    simpa only [Nat.add_assoc] using
      residence_adjacent_valuation_sum hn hnodd h3 h4 h5
  have ha1 : valuation n (p + 1) = 2 := by omega
  have ha2 : valuation n (p + 2) = 1 := by omega
  have ha3 : valuation n (p + 3) = 2 := by omega
  have ha4 : valuation n (p + 4) = 1 := by omega
  have he0 : 2 * orbit n (p + 1) = 3 * orbit n p + 1 := by
    simpa only [ha0, pow_one] using residence_nat_factor n p
  have he1 : 4 * orbit n (p + 2) = 3 * orbit n (p + 1) + 1 := by
    simpa [ha1, Nat.add_assoc] using residence_nat_factor n (p + 1)
  have he2 : 2 * orbit n (p + 3) = 3 * orbit n (p + 2) + 1 := by
    simpa only [ha2, pow_one, Nat.add_assoc] using residence_nat_factor n (p + 2)
  have he3 : 4 * orbit n (p + 4) = 3 * orbit n (p + 3) + 1 := by
    simpa [ha3, Nat.add_assoc] using residence_nat_factor n (p + 3)
  have he4 : 2 * orbit n (p + 5) = 3 * orbit n (p + 4) + 1 := by
    simpa only [ha4, pow_one, Nat.add_assoc] using residence_nat_factor n (p + 4)
  have hwhole : 128 * orbit n (p + 5) = 243 * orbit n p + 319 := by
    nlinarith
  have hstart := h0.1
  have hend := h5.2
  nlinarith

/-- No seven actual consecutive states can all remain inside the corridor. -/
theorem residence_seven_states_impossible {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1) :
    ¬ (∀ j ≤ 6, residenceCorridorAt n (p + j)) := by
  intro hstates
  have h0 : residenceCorridorAt n p := by simpa using hstates 0 (by decide)
  have h1 := hstates 1 (by decide)
  have h2 := hstates 2 (by decide)
  rcases residence_valuation_one_or_two hn hnodd h0 h1 with ha | ha
  · exact residence_six_states_impossible_of_initial_one hn hnodd
      (fun j hj => hstates j (by omega)) ha
  · have hv := residence_adjacent_valuation_sum hn hnodd h0 h1 h2
    have ha1 : valuation n (p + 1) = 1 := by omega
    exact residence_six_states_impossible_of_initial_one (p := p + 1) hn hnodd
      (fun j hj => by simpa only [Nat.add_assoc] using hstates (1 + j) (by omega)) ha1

/-- An entry leaves the corridor within six true accelerated returns. The
exit may be upward and no universal downward exit is asserted. -/
theorem residence_exit_le_six {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hentry : residenceCorridorAt n p) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧
      (orbit n (p + j) < n ∨ 16 * n < 9 * orbit n (p + j) + 8) := by
  by_contra hnot
  apply residence_seven_states_impossible hn hnodd
  intro j hj
  by_cases hz : j = 0
  · simpa [hz] using hentry
  · have hno : ¬ (orbit n (p + j) < n ∨
        16 * n < 9 * orbit n (p + j) + 8) := by
      intro hout
      exact hnot ⟨j, by omega, hj, hout⟩
    constructor <;> omega

theorem residence_exit_le_five_of_initial_one {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1)
    (hentry : residenceCorridorAt n p) (ha : valuation n p = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧
      (orbit n (p + j) < n ∨ 16 * n < 9 * orbit n (p + j) + 8) := by
  by_contra hnot
  apply residence_six_states_impossible_of_initial_one hn hnodd (ha0 := ha)
  intro j hj
  by_cases hz : j = 0
  · simpa [hz] using hentry
  · have hno : ¬ (orbit n (p + j) < n ∨
        16 * n < 9 * orbit n (p + j) + 8) := by
      intro hout
      exact hnot ⟨j, by omega, hj, hout⟩
    constructor <;> omega

/-- A ceiling over EVERY prefix rules out the upward exit, forcing a descent
somewhere in returns one through six. The endpoint itself need not descend. -/
theorem residence_ceiling_descent {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1) (hentry : n ≤ orbit n p)
    (hceiling : ∀ j ≤ 6, 9 * orbit n (p + j) + 8 ≤ 16 * n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ orbit n (p + j) < n := by
  have hstart : residenceCorridorAt n p :=
    ⟨hentry, by simpa using hceiling 0 (by decide)⟩
  obtain ⟨j, hjpos, hjle, hout⟩ := residence_exit_le_six hn hnodd hstart
  refine ⟨j, hjpos, hjle, ?_⟩
  rcases hout with hdown | hup
  · exact hdown
  · have := hceiling j hjle
    omega

/-- The same witness pays the full historical margin at the original n.
The exact episode composition retains both prefix ratio and prefix cost. -/
theorem residence_ceiling_historical_margin {n p : ℕ}
    (hn : 3 ≤ n) (hnodd : n % 2 = 1) (hentry : n ≤ orbit n p)
    (hceiling : ∀ j ≤ 6, 9 * orbit n (p + j) + 8 ≤ 16 * n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ 0 < margin n (p + j) ∧
      margin n (p + j) = margin n p + ratio n p *
        ((n : ℚ) * (ratio (orbit n p) j - 1) - additiveCost (orbit n p) j) := by
  obtain ⟨j, hjpos, hjle, hdown⟩ := residence_ceiling_descent hn hnodd hentry hceiling
  exact ⟨j, hjpos, hjle, (descent_iff_margin_pos n (p + j)).mp hdown,
    margin_shift n p j⟩

end CollatzBandExit

#print axioms CollatzBandExit.residence_valuation_one_or_two
#print axioms CollatzBandExit.residence_no_eleven
#print axioms CollatzBandExit.residence_no_twenty_two
#print axioms CollatzBandExit.residence_adjacent_valuation_sum
#print axioms CollatzBandExit.residence_six_states_impossible_of_initial_one
#print axioms CollatzBandExit.residence_seven_states_impossible
#print axioms CollatzBandExit.residence_exit_le_six
#print axioms CollatzBandExit.residence_exit_le_five_of_initial_one
#print axioms CollatzBandExit.residence_ceiling_descent
#print axioms CollatzBandExit.residence_ceiling_historical_margin
