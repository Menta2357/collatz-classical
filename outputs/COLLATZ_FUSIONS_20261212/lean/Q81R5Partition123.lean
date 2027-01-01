import Q81R5Partition
import Q81R5Capture123

namespace CollatzCharacterBridge.Q81R5Partition123

open Q81R5Historical
open A2CertifiedLanding
open Q81R5FirstThree (Reduced Frontier)

def Covered123 (k : Nat) : Prop := k % 2^22 = 61441

def PendingLow (k : Nat) : Prop :=
  Q81R5Partition.PendingLow k ∧ ¬ Covered123 k

theorem covered_iff (k : Nat) : Covered123 k ↔ ∃ j, k = 61441 + 2^22*j := by
  constructor
  · intro h
    exact ⟨k/2^22, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩
  · rintro ⟨j,rfl⟩
    unfold Covered123
    rw [Nat.add_mul_mod_self_left]

theorem paid {k : Nat} (covered : Covered123 k) : PaidMeeting (N k) := by
  obtain ⟨j,rfl⟩ := (covered_iff k).mp covered
  exact Q81R5Capture123.paid j

theorem complement {k : Nat} (outside : ¬ Covered123 k) :
    Reduced (N k) (Q k) ∨ Frontier (N k) (Y k) 90 138 costY ∨ PendingLow k := by
  rcases Q81R5Partition.partition k with reduced | frontier | pending
  · exact Or.inl reduced
  · exact Or.inr (Or.inl frontier)
  · exact Or.inr (Or.inr ⟨pending,outside⟩)

theorem partition (k : Nat) :
    PaidMeeting (N k) ∨ Reduced (N k) (Q k) ∨
      Frontier (N k) (Y k) 90 138 costY ∨ PendingLow k := by
  by_cases covered : Covered123 k
  · exact Or.inl (paid covered)
  · exact Or.inr (complement covered)

end CollatzCharacterBridge.Q81R5Partition123
