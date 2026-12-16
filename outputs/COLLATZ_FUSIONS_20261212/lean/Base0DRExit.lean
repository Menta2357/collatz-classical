import K2LongParameter
import MixedPairDR

namespace Base0DRExit

open CollatzCharacterBridge.CoberturaInverted
open Base0Regional574 Base0Variable620 TerrasClock VecinosResiduals

def parameter (s : Nat) : Nat := 5836022380 + 2^36 * s
def index (s : Nat) : Nat := w (parameter s)
def oddPart (s : Nat) : Nat := 6232119603 + 73383542784 * s
def initial (s : Nat) : Nat := 30666702536462 + 361102068154368 * s
def afterD (s : Nat) : Nat := 4312505044190 + 50779978334208 * s
def afterDR (s : Nat) : Nat := 909669032759 + 10711401679872 * s
def terminal (s : Nat) : Nat := 647606176643 + 7625597484987 * s
def auxiliaryTerminal (s : Nat) : Nat := 17250020176760 + 203119913336832 * s

theorem parameter_phase (s : Nat) : parameter s % 1024 = 620 := by
  unfold parameter
  omega

theorem first_rupture_data (s : Nat) :
    B (parameter s) + 1 = 2^11 * oddPart s ∧ oddPart s % 2 = 1 ∧
      G 11 (oddPart s) = 4 * initial s + 1 := by
  unfold B parameter oddPart G initial
  omega

theorem initial_cut (s : Nat) : Base0Early620.J (G 11 (oddPart s)) = initial s := by
  rw [(first_rupture_data s).2.2]
  unfold Base0Early620.J
  split <;> omega

theorem original_cuts (s : Nat) :
    orbit (X (index s)) 26 = initial s ∧
      orbit (X (a (parameter s))) 13 = 9 * initial s + 2 := by
  obtain ⟨entry, odd, _⟩ := first_rupture_data s
  have cuts := Base0Early620.cut (parameter s) 11 (oddPart s) (by decide) entry odd
  rw [initial_cut s] at cuts
  exact cuts

theorem index_in_low0 (s : Nat) : LowRank (index s) ∧ Eligible0 (index s) := by
  have indexValue : index s = 430278258096124 + 5066549580791808 * s := by
    unfold index w parameter
    omega
  rw [indexValue]
  constructor
  · refine ⟨1, 215139129048063 + 2533274790395904 * s, by decide, by omega, ?_⟩
    omega
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      omega
    · rintro ⟨m, hm⟩
      omega
    · rintro (⟨b, k, c, atIndex, reserve, phase⟩ | ⟨b, _, _, atIndex, _, _⟩)
      · have residue : (9 * b + 1) % 64 = 56 := by omega
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at reserve phase
          omega
        | succ k =>
          have factor : 2 * 4 ^ (k + 1) * c = 8 * (4 ^ k * c) := by
            rw [Nat.pow_succ]
            change 2 * (4 ^ k * 4) * c = (2 * 4) * (4 ^ k * c)
            ac_rfl
          rw [factor] at reserve
          cases k with
          | zero =>
            simp at reserve phase
            omega
          | succ k =>
            have factor : 8 * (4 ^ (k + 1) * c) = 32 * (4 ^ k * c) := by
              rw [Nat.pow_succ]
              change 8 * ((4 ^ k * 4) * c) = (8 * 4) * (4 ^ k * c)
              ac_rfl
            rw [factor] at reserve
            omega
      · omega

theorem route (s : Nat) : MixedPairDR.Route (initial s) (afterDR s) 1 1 := by
  refine .d (by unfold initial; omega) ?_
  rw [show Base0Early620.D (initial s) = afterD s by unfold Base0Early620.D initial afterD; omega]
  refine .r (by unfold afterD; omega) ?_
  rw [show MixedPairDR.R (afterD s) = afterDR s by unfold MixedPairDR.R afterD afterDR; omega]
  exact .stop _

theorem new_exit (s : Nat) :
    afterDR s % 64 ≠ 14 ∧ afterDR s % 128 ≠ 94 ∧
      ∀ clock z, ¬ MixedPairDR.Exit (afterDR s) clock z := by
  have phase : afterDR s % 1024 = 823 := by unfold afterDR; omega
  refine ⟨by omega, by omega, ?_⟩
  intro clock z old
  generalize eq : afterDR s = x at old
  rw [eq] at phase
  cases old <;> omega

theorem exit_books (s : Nat) :
    Path (afterDR s) 10 (terminal s) 6 1121 "OOOEEOOOEE" ∧
      Path (9 * afterDR s + 2) 10 (terminal s) 4 959 "OEOEEEEOEO" := by
  constructor
  · have base : Path 909669032759 10 647606176643 6 1121 "OOOEEOOOEE" := by
      unfold Path
      decide +kernel
    rw [show afterDR s = 909669032759 + 2^10 * (10460353203 * s) by unfold afterDR; omega,
        show terminal s = 647606176643 + 3^6 * (10460353203 * s) by unfold terminal; omega]
    exact liftPath base _
  · have base : Path 8187021294833 10 647606176643 4 959 "OEOEEEEOEO" := by
      unfold Path
      decide +kernel
    rw [show 9 * afterDR s + 2 = 8187021294833 + 2^10 * (94143178827 * s) by unfold afterDR; omega,
        show terminal s = 647606176643 + 3^4 * (94143178827 * s) by unfold terminal; omega]
    exact liftPath base _

theorem auxiliary_books (s : Nat) :
    Path (X (a (parameter s))) 17 (auxiliaryTerminal s) 11 175099 "OOOOOOOOOOOEEEEEE" ∧
      Path (Y (a (parameter s))) 17 (auxiliaryTerminal s) 9 135733 "OEOOEOOEOOEEEOEEO" := by
  constructor
  · have base : Path 12763380946943 17 17250020176760 11 175099 "OOOOOOOOOOOEEEEEE" := by
      unfold Path
      decide +kernel
    rw [show X (a (parameter s)) = 12763380946943 + 2^17 * (1146617856 * s) by
          unfold X a parameter; omega,
        show auxiliaryTerminal s = 17250020176760 + 3^11 * (1146617856 * s) by
          unfold auxiliaryTerminal; omega]
    exact liftPath base _
  · have base : Path 114870428522489 17 17250020176760 9 135733 "OEOOEOOEOOEEEOEEO" := by
      unfold Path
      decide +kernel
    rw [show Y (a (parameter s)) = 114870428522489 + 2^17 * (10319560704 * s) by
          unfold Y a parameter; omega,
        show auxiliaryTerminal s = 17250020176760 + 3^9 * (10319560704 * s) by
          unfold auxiliaryTerminal; omega]
    exact liftPath base _

/-- The two original arms meet after the physical D/R route and auxiliary confluence. -/
theorem historical_meeting (s : Nat) :
    orbit (X (index s)) 49 = terminal s ∧ orbit (Y (index s)) 49 = terminal s := by
  obtain ⟨left, right⟩ := exit_books s
  have exitMeet : MixedPairDR.Meet (afterDR s) 10 (terminal s) := ⟨left.1, right.1⟩
  obtain ⟨routedX, routedAux⟩ := MixedPairDR.transport (route s) exitMeet
  obtain ⟨cutX, cutAux⟩ := original_cuts s
  have auxAtTerminal : orbit (X (a (parameter s))) 36 = terminal s := by
    rw [show 36 = 13 + 23 by decide, orbit_add, cutAux]
    exact routedAux
  obtain ⟨auxX, auxY⟩ := auxiliary_books s
  have fromAuxY : orbit (Y (a (parameter s))) 36 = terminal s := by
    rw [show 36 = 17 + 19 by decide, orbit_add, auxY.1, ← auxX.1, ← orbit_add]
    exact auxAtTerminal
  constructor
  · rw [show 49 = 26 + 23 by decide, orbit_add, cutX]
    exact routedX
  · unfold index
    rw [show 49 = 13 + 36 by decide, orbit_add, (py (parameter s)).1]
    exact fromAuxY

set_option maxRecDepth 8192 in
theorem historical_books (s : Nat) :
    Path (X (index s)) 49 (terminal s) 24 709075825643722
      "EOOEOOEOOEOEEEOEEEEOOOOOEEEOOOEOEEEEOEEOOOEEOOOEE" ∧
    Path (Y (index s)) 49 (terminal s) 22 709013063524504
      "EEEOEEEEOOOEEOEOOEOOEOOEEEOEEOEEEOOOOEOOEOEEEEOEO" := by
  constructor
  · have base : Path 1290834774288374 49 647606176643 24 709075825643722
        "EOOEOOEOOEOEEEOEEEEOOOOOEEEOOOEOEEEEOEEOOOEEOOOEE" := by
      unfold Path
      decide +kernel
    rw [show X (index s) = 1290834774288374 + 2^49 * (27 * s) by unfold X index w parameter; omega,
        show terminal s = 647606176643 + 3^24 * (27 * s) by unfold terminal; omega]
    exact liftPath base _
  · have base : Path 11617512968595368 49 647606176643 22 709013063524504
        "EEEOEEEEOOOEEOEOOEOOEOOEEEOEEOEEEOOOOEOOEOEEEEOEO" := by
      unfold Path
      decide +kernel
    rw [show Y (index s) = 11617512968595368 + 2^49 * (243 * s) by unfold Y index w parameter; omega,
        show terminal s = 647606176643 + 3^22 * (243 * s) by unfold terminal; omega]
    exact liftPath base _

theorem transfer (s : Nat) : Transfer (index s) := by
  intro hx
  obtain ⟨left, right⟩ := historical_meeting s
  have atMeeting := (converges_shift (X (index s)) 49).mpr hx
  rw [left, ← right] at atMeeting
  exact (converges_shift (Y (index s)) 49).mp atMeeting

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → (¬ ∃ s, i = index s) → Transfer i

theorem remaining_iff : LowResidual0 ↔ Remaining0 := by
  constructor
  · intro base i rank phase _
    exact base i rank phase
  · intro remaining i rank phase
    by_cases covered : ∃ s, i = index s
    · obtain ⟨s, rfl⟩ := covered
      exact transfer s
    · exact remaining i rank phase covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ K2LongParameter.Remaining65) :=
  K2LongParameter.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end Base0DRExit
