import Q81R5DoubleRun
import Q81R5PartitionCofactor5

namespace CollatzCharacterBridge.Q81R5PartitionDoubleRun

open Q81R5Historical
open A2CertifiedLanding (PaidMeeting)
open Q81R5FirstThree (Reduced Frontier)
open Q81R5Partition123 (Covered123)
open Q81R5PartitionCofactor5 (Covered5)

def CoveredDoubleRun (k : Nat) : Prop := k % 2^25 = 24702977

def PendingLow (k : Nat) : Prop :=
  Q81R5PartitionCofactor5.PendingLow k ∧ ¬ CoveredDoubleRun k

theorem covered_iff (k : Nat) :
    CoveredDoubleRun k ↔ ∃ s, k = 24702977 + 2^25*s := by
  constructor
  · intro h
    exact ⟨k/2^25, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩
  · rintro ⟨s,rfl⟩
    unfold CoveredDoubleRun
    rw [Nat.add_mul_mod_self_left]

theorem disjoint {k : Nat} (h : CoveredDoubleRun k) :
    ¬ Covered123 k ∧ ¬ Covered5 k := by
  obtain ⟨s,rfl⟩ := (covered_iff k).mp h
  exact Q81R5DoubleRun.outside s

theorem preserves123 {k : Nat} (h : Covered123 k) :
    ¬ CoveredDoubleRun k ∧ PaidMeeting (N k) :=
  ⟨fun hd => (disjoint hd).1 h, Q81R5Partition123.paid h⟩

theorem preserves5 {k : Nat} (h : Covered5 k) :
    ¬ CoveredDoubleRun k ∧ PaidMeeting (N k) :=
  ⟨fun hd => (disjoint hd).2 h, Q81R5PartitionCofactor5.paid5 h⟩

theorem partition (k : Nat) :
    PaidMeeting (N k) ∨ Reduced (N k) (Q k) ∨
      Frontier (N k) (Y k) 90 138 costY ∨ PendingLow k := by
  by_cases h : CoveredDoubleRun k
  · obtain ⟨s,rfl⟩ := (covered_iff k).mp h
    exact Or.inl (Q81R5DoubleRun.paid s)
  · rcases Q81R5PartitionCofactor5.partition k with paid | reduced | frontier | pending
    · exact Or.inl paid
    · exact Or.inr (Or.inl reduced)
    · exact Or.inr (Or.inr (Or.inl frontier))
    · exact Or.inr (Or.inr (Or.inr ⟨pending,h⟩))

end CollatzCharacterBridge.Q81R5PartitionDoubleRun
