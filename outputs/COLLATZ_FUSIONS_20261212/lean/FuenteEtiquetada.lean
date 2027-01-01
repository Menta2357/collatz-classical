import CoberturaInverted
import Base65H0

namespace FuenteEtiquetada

open CollatzCharacterBridge TerrasClock

def original (t : Nat) := 5806073 + 286654464 * t
def source (t : Nat) := 5511233 + 272097792 * t
def meeting (t : Nat) := 871895 + 43046721 * t

def Book (x z clock odds cost : Nat) : Prop :=
  orbit x clock = z ∧ oddCount x clock = odds ∧ additive x clock = cost

theorem same_original (t : Nat) :
    original t = CoberturaInverted.Y (Base65H0.seed t) := by
  unfold original CoberturaInverted.Y Base65H0.seed Base65Nexo.seed
  omega

theorem same_meeting (t : Nat) : meeting t = Base65H0.L t := rfl

-- OEOOEOOEOOEEE / OOEE
theorem original_book (t : Nat) : Book (original t) (meeting t) 17 9 86581 := by
  have entry : original t = 5806073 + 2^17 * (2187 * t) := by
    unfold original
    omega
  have base : Book 5806073 871895 17 9 86581 := by unfold Book; decide
  obtain ⟨step, odds, cost⟩ := CoberturaInverted.cylinder 5806073 17 (2187 * t)
  rw [← entry] at step odds cost
  refine ⟨?_, odds.trans base.2.1, cost.trans base.2.2⟩
  rw [step, base.1, base.2.1]
  unfold meeting
  omega

-- OEOEOEEEO
theorem source_book (t : Nat) : Book (source t) (meeting t) 9 4 367 := by
  have entry : source t = 5511233 + 2^9 * (531441 * t) := by
    unfold source
    omega
  have base : Book 5511233 871895 9 4 367 := by unfold Book; decide
  obtain ⟨step, odds, cost⟩ := CoberturaInverted.cylinder 5511233 9 (531441 * t)
  rw [← entry] at step odds cost
  refine ⟨?_, odds.trans base.2.1, cost.trans base.2.2⟩
  rw [step, base.1, base.2.1]
  unfold meeting
  omega

theorem source_conditions (t : Nat) :
    0 < source t ∧ source t < original t ∧
      source t % 27 = 20 ∧ original t % 27 = 20 := by
  unfold source original
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem source_outside_family (t r : Nat) : source t ≠ original r := by
  intro equal
  have residues := congrArg (fun n : Nat => n % 2187) equal
  change source t % 2187 = original r % 2187 at residues
  unfold source original at residues
  omega

theorem convergence_iff (t : Nat) :
    CoberturaInverted.Converges (original t) ↔ CoberturaInverted.Converges (source t) := by
  have left := CoberturaInverted.converges_shift (original t) 17
  have right := CoberturaInverted.converges_shift (source t) 9
  rw [(original_book t).1] at left
  rw [(source_book t).1] at right
  exact left.symm.trans right

theorem excludes_minimal_label (t : Nat)
    (smaller : ∀ x, 0 < x → x < original t → x % 27 = 20 →
      CoberturaInverted.Converges x) : CoberturaInverted.Converges (original t) := by
  obtain ⟨positive, less, label, _⟩ := source_conditions t
  exact (convergence_iff t).mpr (smaller _ positive less label)

theorem restore_labels
    (remaining : ∀ x, x % 27 = 20 → (∀ t, x ≠ original t) →
      CoberturaInverted.Converges x) :
    ∀ x, x % 27 = 20 → CoberturaInverted.Converges x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro label
    by_cases inFamily : ∃ t, x = original t
    · obtain ⟨t, rfl⟩ := inFamily
      exact excludes_minimal_label t (fun y _ less phase => ih y less phase)
    · exact remaining x label (fun t equal => inFamily ⟨t, equal⟩)

def earlierLabel (q : Nat) := 735662 + 2324522934 * q
def pivotQ (q : Nat) := 367831 + 1162261467 * q

theorem earlier_label_book (q : Nat) :
    Book (original (64 * q)) (earlierLabel q) 22 12 4828055 := by
  have entry : original (64 * q) = 5806073 + 2^22 * (4374 * q) := by
    unfold original
    omega
  have base : Book 5806073 735662 22 12 4828055 := by unfold Book; decide
  obtain ⟨step, odds, cost⟩ := CoberturaInverted.cylinder 5806073 22 (4374 * q)
  rw [← entry] at step odds cost
  refine ⟨?_, odds.trans base.2.1, cost.trans base.2.2⟩
  rw [step, base.1, base.2.1]
  unfold earlierLabel
  omega

theorem earlier_label_conditions (q : Nat) :
    0 < earlierLabel q ∧ earlierLabel q < original (64 * q) ∧
      earlierLabel q % 27 = 20 := by
  unfold earlierLabel original
  exact ⟨by omega, by omega, by omega⟩

theorem earlier_label_to_Q (q : Nat) : Book (earlierLabel q) (pivotQ q) 1 0 0 := by
  have even : earlierLabel q % 2 = 0 := by unfold earlierLabel; omega
  unfold Book
  simp [orbit, oddCount, additive, shortcut, even]
  unfold earlierLabel pivotQ
  omega

theorem contrast_at_zero : Book (original 0) 620716 27 15 289741037 := by
  unfold Book
  decide

#print axioms original_book
#print axioms source_book
#print axioms excludes_minimal_label
#print axioms restore_labels
#print axioms earlier_label_book

end FuenteEtiquetada
