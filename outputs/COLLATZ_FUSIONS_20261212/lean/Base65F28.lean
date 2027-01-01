import CoberturaInverted

namespace Base65F28

open CollatzCharacterBridge TerrasClock

def index (s : Nat) : Nat := 215039 + 10616832 * (2048 * s)

def origin (s : Nat) : Nat := 5806073 + 587068342272 * s

def target (s : Nat) : Nat := 310358 + 31381059609 * s

theorem same_index (s : Nat) : origin s = CoberturaInverted.Y (index s) := by
  unfold origin index CoberturaInverted.Y
  omega

private theorem base_book :
    orbit 5806073 28 = 310358 ∧
    oddCount 5806073 28 = 15 ∧ additive 5806073 28 = 289741037 := by
  decide

theorem historical_book (s : Nat) :
    orbit (origin s) 28 = target s ∧
    oddCount (origin s) 28 = 15 ∧ additive (origin s) 28 = 289741037 := by
  have entry : origin s = 5806073 + 2^28 * (2187*s) := by unfold origin; omega
  obtain ⟨atBase,count,cost⟩ := base_book
  obtain ⟨atLift,countLift,costLift⟩ := CoberturaInverted.cylinder 5806073 28 (2187*s)
  rw [← entry] at atLift countLift costLift
  refine ⟨?_,countLift.trans count,costLift.trans cost⟩
  rw [atLift, atBase, count, target, ← Nat.mul_assoc]

theorem smaller_label (s : Nat) :
    0 < target s ∧ target s < origin s ∧ target s % 27 = 20 := by
  unfold target origin
  constructor
  · omega
  · constructor <;> omega

theorem excludes_minimal_label (s : Nat)
    (smaller : ∀ x, 0 < x → x < origin s → x % 27 = 20 → CoberturaInverted.Converges x) :
    CoberturaInverted.Converges (origin s) := by
  obtain ⟨pos,price,phase⟩ := smaller_label s
  apply (CoberturaInverted.converges_shift (origin s) 28).mp
  rw [(historical_book s).1]
  exact smaller _ pos price phase

theorem transfer_of_smaller_labels (s : Nat)
    (smaller : ∀ x, 0 < x → x < origin s → x % 27 = 20 → CoberturaInverted.Converges x) :
    CoberturaInverted.Transfer (index s) := by
  intro _
  rw [← same_index]
  exact excludes_minimal_label s smaller

end Base65F28
