import FuenteEtiquetada
import VecinosResiduals

namespace DescensoPosterior

open CollatzCharacterBridge.CoberturaInverted TerrasClock FuenteEtiquetada VecinosResiduals

def originalIndex (t : Nat) := Base65H0.seed t
def sourceIndex (t : Nat) := 204119 + 10077696 * t

theorem index_books (t : Nat) :
    original t = Y (originalIndex t) ∧ source t = Y (sourceIndex t) ∧
      X (originalIndex t) = 645119 + 31850496 * t ∧
      X (sourceIndex t) = 612359 + 30233088 * t := by
  refine ⟨same_original t, ?_, ?_, ?_⟩
  · unfold source Y sourceIndex
    omega
  · unfold X originalIndex Base65H0.seed Base65Nexo.seed
    omega
  · unfold X sourceIndex
    omega

private theorem no_neighbor_of_three {u : Nat} (phase : u % 4 = 3) :
    ¬ Fusion701Pruned.NeighborGuard u := by
  rintro (⟨a, k, c, eq, _, _⟩ | ⟨a, k, c, eq, _, _⟩) <;> omega

theorem index_ranks (t : Nat) : LowRank (originalIndex t) ∧ LowRank (sourceIndex t) := by
  constructor
  · refine ⟨0, originalIndex t + 2, by decide, ?_, by simp⟩
    unfold originalIndex Base65H0.seed Base65Nexo.seed
    omega
  · refine ⟨0, sourceIndex t + 2, by decide, ?_, by simp⟩
    unfold sourceIndex
    omega

theorem index_guards0 (t : Nat) :
    ¬ Eligible0 (originalIndex t) ∧ ¬ Eligible0 (sourceIndex t) ∧
      ¬ Fusion701Pruned.NeighborGuard (originalIndex t) ∧
      ¬ Fusion701Pruned.NeighborGuard (sourceIndex t) := by
  refine ⟨?_, ?_, no_neighbor_of_three ?_, no_neighbor_of_three ?_⟩
  · intro guard
    apply guard.1
    unfold originalIndex Base65H0.seed Base65Nexo.seed
    exact ⟨71680 + 3538944 * t, by omega⟩
  · intro guard
    apply guard.1
    unfold sourceIndex
    exact ⟨68040 + 3359232 * t, by omega⟩
  · unfold originalIndex Base65H0.seed Base65Nexo.seed
    omega
  · unfold sourceIndex
    omega

theorem source_ineligible65 (t : Nat) : ¬ Eligible65 (sourceIndex t) := by
  intro guard
  have phase := guard.1
  unfold sourceIndex at phase
  omega

theorem original_eligible65_iff (t : Nat) :
    Eligible65 (originalIndex t) ↔ ¬ Base65H0.Guard (Base65H0.L t) := by
  constructor
  · intro guard h0
    exact guard.2.2 (Or.inr (Or.inr ⟨t, rfl, h0⟩))
  · intro noH0
    refine ⟨?_, ?_, ?_⟩
    · unfold originalIndex Base65H0.seed Base65Nexo.seed
      omega
    · rintro ⟨m, hm⟩
      unfold originalIndex Base65H0.seed Base65Nexo.seed at hm
      omega
    · rintro (⟨p, eq⟩ | ⟨j, a, k, c, eq, pivot, _, _⟩ | ⟨p, eq, guard⟩)
      · unfold originalIndex Base65H0.seed Base65Nexo.seed Base65Odd.seed at eq
        omega
      · have param : j = 16 * t := by
          unfold originalIndex Base65H0.seed Base65Nexo.seed at eq
          omega
        rw [param] at pivot
        unfold Base65Nexo.pivot at pivot
        omega
      · have param : p = t := by
          unfold originalIndex Base65H0.seed Base65Nexo.seed at eq
          omega
        rw [param] at guard
        exact noH0 guard

private theorem no_guard_at_twenty_three {z : Nat} (phase : z % 64 = 23) :
    ¬ Base65H0.Guard z := by
  intro guard
  cases guard <;> omega

theorem original_eligible65 (q : Nat) : Eligible65 (originalIndex (2048 * q)) := by
  apply (original_eligible65_iff _).mpr
  apply no_guard_at_twenty_three
  unfold Base65H0.L
  omega

def lateIndex (q : Nat) := 11494 + 1162261467 * q
def lateLabel (q : Nat) := 310358 + 31381059609 * q

theorem lateLabel_index (q : Nat) : lateLabel q = Y (lateIndex q) := by
  unfold lateLabel lateIndex Y
  omega

-- OOOEEE / OOOEE, continued from the parent meeting.
theorem tail_book (q : Nat) : Book (meeting (2048 * q)) (lateLabel q) 11 6 1729 := by
  have entry : meeting (2048 * q) = 871895 + 2^11 * (43046721 * q) := by
    unfold meeting
    omega
  have base : Book 871895 310358 11 6 1729 := by unfold Book; decide
  obtain ⟨state, odds, cost⟩ := cylinder 871895 11 (43046721 * q)
  rw [← entry] at state odds cost
  refine ⟨?_, odds.trans base.2.1, cost.trans base.2.2⟩
  rw [state, base.1, base.2.1]
  unfold lateLabel
  omega

private theorem compose_books {x y z j k s r B D : Nat}
    (first : Book x y j s B) (second : Book y z k r D) :
    Book x z (j+k) (s+r) (3^r*B + 2^j*D) := by
  obtain ⟨step, odds, cost⟩ := first
  obtain ⟨step', odds', cost'⟩ := second
  exact ⟨by rw [orbit_add, step, step'], by rw [oddCount_add, step, odds, odds'],
    by rw [additive_add, step, odds', cost, cost']⟩

theorem original_to_late (q : Nat) :
    Book (original (2048 * q)) (lateLabel q) 28 15 289741037 := by
  have book := compose_books (original_book (2048 * q)) (tail_book q)
  simpa only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] using book

theorem source_to_late (q : Nat) :
    Book (source (2048 * q)) (lateLabel q) 20 10 1152791 := by
  have book := compose_books (source_book (2048 * q)) (tail_book q)
  simpa only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] using book

theorem smaller_label (q : Nat) :
    0 < lateLabel q ∧ lateLabel q < source (2048 * q) ∧
      lateLabel q < original (2048 * q) ∧ lateLabel q % 27 = 20 := by
  unfold lateLabel source original
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem convergence_iff_late (q : Nat) :
    Converges (lateLabel q) ↔ Converges (original (2048 * q)) := by
  simpa only [(original_to_late q).1] using converges_shift (original (2048 * q)) 28

theorem excludes_minimal_label (q : Nat)
    (smaller : ∀ x, 0 < x → x < original (2048 * q) → x % 27 = 20 → Converges x) :
    Converges (original (2048 * q)) := by
  obtain ⟨positive, _, less, label⟩ := smaller_label q
  exact (convergence_iff_late q).mp (smaller _ positive less label)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem late_at_zero_to_one : Book (lateLabel 0) 1 93 47 1651469067465709393801996046 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

theorem absolute_original_at_zero : Converges (original 0) :=
  (convergence_iff_late 0).mp ⟨93, late_at_zero_to_one.1⟩

theorem late_eligible0 (p : Nat) : LowRank (lateIndex (16 * p)) ∧ Eligible0 (lateIndex (16 * p)) := by
  have two : lateIndex (16 * p) % 4 = 2 := by unfold lateIndex; omega
  have three : (lateIndex (16 * p) + 1) % 3 = 2 := by unfold lateIndex; omega
  constructor
  · refine ⟨3, 1437 + 2324522934 * p, by decide, by omega, ?_⟩
    unfold lateIndex
    omega
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      omega
    · rintro ⟨m, hm⟩
      omega
    · rintro (⟨a, k, c, eq, _, _⟩ | ⟨a, k, c, eq, _, _⟩) <;> omega

theorem transfer_from_late (p : Nat) (base0 : LowResidual0)
    (antecedent : Converges (X (originalIndex (32768 * p))) →
      Converges (X (lateIndex (16 * p)))) : Transfer (originalIndex (32768 * p)) := by
  obtain ⟨rank, guard⟩ := late_eligible0 p
  intro start
  have reached := base0 _ rank guard (antecedent start)
  rw [← lateLabel_index] at reached
  simpa only [show 2048 * (16 * p) = 32768 * p by omega, (index_books _).1] using
    (convergence_iff_late (16 * p)).mp reached

#print axioms original_eligible65
#print axioms tail_book
#print axioms original_to_late
#print axioms source_to_late
#print axioms excludes_minimal_label
#print axioms absolute_original_at_zero
#print axioms transfer_from_late

end DescensoPosterior
