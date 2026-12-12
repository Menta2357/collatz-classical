import Q81R5Partition123
import Q81R5Cofactor5

namespace CollatzCharacterBridge.Q81R5PartitionCofactor5

open Q81R5Historical
open A2CertifiedLanding (PaidMeeting)
open Q81R5FirstThree (Reduced Frontier)
open Q81R5Partition123 (Covered123)

def Covered5 (k : Nat) : Prop := k % 2^24 = 3207169

def PendingLow (k : Nat) : Prop :=
  Q81R5Partition123.PendingLow k ∧ ¬ Covered5 k

theorem covered_iff (k : Nat) : Covered5 k ↔ ∃ s, k = 3207169 + 2^24*s := by
  constructor
  · intro h
    exact ⟨k/2^24, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩
  · rintro ⟨s,rfl⟩
    unfold Covered5
    rw [Nat.add_mul_mod_self_left]

theorem disjoint {k : Nat} (h : Covered5 k) : ¬ Covered123 k := by
  obtain ⟨s,rfl⟩ := (covered_iff k).mp h
  exact Q81R5Cofactor5.outside123 s

theorem paid5 {k : Nat} (h : Covered5 k) : PaidMeeting (N k) := by
  obtain ⟨s,rfl⟩ := (covered_iff k).mp h
  exact Q81R5Cofactor5.paid s

theorem preserves123 {k : Nat} (h : Covered123 k) :
    ¬ Covered5 k ∧ PaidMeeting (N k) :=
  ⟨fun h5 => disjoint h5 h, Q81R5Partition123.paid h⟩

theorem partition (k : Nat) :
    PaidMeeting (N k) ∨ Reduced (N k) (Q k) ∨
      Frontier (N k) (Y k) 90 138 costY ∨ PendingLow k := by
  by_cases h : Covered5 k
  · exact Or.inl (paid5 h)
  · rcases Q81R5Partition123.partition k with paid | reduced | frontier | pending
    · exact Or.inl paid
    · exact Or.inr (Or.inl reduced)
    · exact Or.inr (Or.inr (Or.inl frontier))
    · exact Or.inr (Or.inr (Or.inr ⟨pending,h⟩))

end CollatzCharacterBridge.Q81R5PartitionCofactor5
