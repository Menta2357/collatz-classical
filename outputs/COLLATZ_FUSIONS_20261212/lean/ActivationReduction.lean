import PairedWindow
import CoalescenceTransfer
import ModularDescent
import SevenWindow

set_option Elab.async false

namespace CollatzBandExit

/-- A concrete target property, not an asserted global theorem. -/
def reachesOne (n : ℕ) : Prop := ∃ t : ℕ, orbit n t = 1

/-- An actual encounter with a positive odd source below the ORIGINAL seed. -/
def smallerSourceExit (n : ℕ) : Prop :=
  ∃ m r s : ℕ, 0 < m ∧ m % 2 = 1 ∧ m < n ∧ orbit n r = orbit m s

def windowActivation (n : ℕ) : Prop :=
  ∃ p h : ℕ, ((n : ℚ) + additiveCost n p) * pairedWindowFactor n ^ h <
    (n : ℚ) * ratio n (p + 2 * h)

def sevenWindowActivation (n : ℕ) : Prop :=
  ∃ p h : ℕ, ((n : ℚ) + additiveCost n p) * sevenWindowFactor n ^ h <
    (n : ℚ) * ratio n (p + 7 * h)

def dyadicActivation (n : ℕ) : Prop :=
  ∃ p k q : ℕ, 0 < q ∧ q % 2 = 1 ∧
    orbit n p = 1 + 4 ^ (k + 1) * q ∧
    3 ^ k * (orbit n p - 1) < 4 ^ (k + 1) * n

theorem window_activation_yields_smaller_source {n : ℕ}
    (hn : 3 ≤ n) (ho : n % 2 = 1) (h : windowActivation n) :
    smallerSourceExit n := by
  obtain ⟨p, h, hforce⟩ := h
  obtain ⟨j, _hj, hdesc⟩ := paired_window_descent hn ho hforce
  refine ⟨orbit n (p + j), p + j, 0, orbit_pos (by omega) _,
    orbit_odd ho _, hdesc, ?_⟩
  rfl

theorem seven_window_activation_yields_smaller_source {n : ℕ}
    (hn : 3 ≤ n) (ho : n % 2 = 1) (h : sevenWindowActivation n) :
    smallerSourceExit n := by
  obtain ⟨p, h, hforce⟩ := h
  obtain ⟨j, _hj, hdesc⟩ := seven_window_descent hn ho hforce
  refine ⟨orbit n (p + j), p + j, 0, orbit_pos (by omega) _,
    orbit_odd ho _, hdesc, ?_⟩
  rfl

theorem dyadic_activation_yields_smaller_source {n : ℕ}
    (h : dyadicActivation n) : smallerSourceExit n := by
  obtain ⟨p,k,q,hqp,hqo,hshape,hheight⟩ := h
  obtain ⟨hpos,hodd,hlt,hmeet⟩ :=
    dyadic_coalescence_with_smaller_source hshape hqp hqo hheight
  refine ⟨3 ^ k * q, p + k + 1, 1, hpos, hodd, hlt, ?_⟩
  simpa only [orbit_succ, orbit_zero] using hmeet

/-- Under an explicit smaller-source induction premise, an exit suffices. -/
theorem reaches_one_of_smaller_source_exit {n : ℕ}
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (h : smallerSourceExit n) : reachesOne n := by
  obtain ⟨m,r,s,hpos,hodd,hlt,hmeet⟩ := h
  exact coalescence_transfers_reaches_one hmeet (hsmaller m hlt hpos hodd)

/-- A hypothetical minimal exception must avoid every already certified exit.
Neither the induction premise nor the failure premise is asserted to exist. -/
theorem minimal_failure_forbids_exits {n : ℕ}
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) : ¬ smallerSourceExit n := by
  intro h
  exact hfail (reaches_one_of_smaller_source_exit hsmaller h)

theorem minimal_failure_forbids_activations {n : ℕ}
    (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) :
    ¬ (windowActivation n ∨ dyadicActivation n) := by
  intro h
  apply minimal_failure_forbids_exits hsmaller hfail
  rcases h with h | h
  · exact window_activation_yields_smaller_source hn ho h
  · exact dyadic_activation_yields_smaller_source h

theorem minimal_failure_forbids_seven_window {n : ℕ}
    (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hsmaller : ∀ a < n, 0 < a → a % 2 = 1 → reachesOne a)
    (hfail : ¬ reachesOne n) : ¬ sevenWindowActivation n := by
  intro h
  exact minimal_failure_forbids_exits hsmaller hfail
    (seven_window_activation_yields_smaller_source hn ho h)

/-- Well-founded coverage would close convergence. Coverage is an explicit
UNPROVED premise, never silently promoted by the kernel or by axiom counts. -/
theorem all_reach_one_of_exit_coverage
    (hcover : ∀ n : ℕ, 0 < n → n % 2 = 1 → 1 < n → smallerSourceExit n) :
    ∀ n : ℕ, 0 < n → n % 2 = 1 → reachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho
    by_cases he : n = 1
    · subst n
      exact ⟨0, rfl⟩
    · apply reaches_one_of_smaller_source_exit
      · intro a ha hap hao
        exact ih a ha hap hao
      · exact hcover n hn ho (by omega)

/-- External finite verification can serve as a base, but an outside-base
coverage premise is still required. No external computation is an axiom. -/
theorem all_reach_one_of_finite_base_and_exit_coverage (B : ℕ)
    (hbase : ∀ a < B, 0 < a → a % 2 = 1 → reachesOne a)
    (hcover : ∀ n : ℕ, B ≤ n → n % 2 = 1 → 1 < n → smallerSourceExit n) :
    ∀ n : ℕ, 0 < n → n % 2 = 1 → reachesOne n := by
  apply all_reach_one_of_exit_coverage
  intro n hn ho hgt
  by_cases hB : n < B
  · obtain ⟨r, hr⟩ := hbase n hB hn ho
    exact ⟨1, r, 0, by norm_num, by norm_num, hgt, by simpa using hr⟩
  · exact hcover n (by omega) ho hgt

/-- A sparse modular lift of a finite base. It does not extend a contiguous
verification interval or establish convergence of every larger natural. -/
theorem class32_reaches_one_from_finite_base (B t : ℕ)
    (hbase : ∀ a < B, 0 < a → a % 2 = 1 → reachesOne a)
    (hbelow : 27 * t + 10 < B) : reachesOne (32 * t + 11) := by
  have hbound := orbit_32t_add_11_le t
  have ho : (32 * t + 11) % 2 = 1 := by omega
  have hm := hbase (orbit (32 * t + 11) 3) (by omega)
    (orbit_pos (by omega) 3) (orbit_odd ho 3)
  exact coalescence_transfers_reaches_one (r := 3) (s := 0) rfl hm

end CollatzBandExit
