import Q81R5PairDeficient
import Q81R5PartitionDoubleRun

namespace CollatzCharacterBridge.Q81R5PartitionPair

open Q81R5Historical
open StagedCylinder (compose)
open A2CertifiedLanding (PaidMeeting)
open Q81R5FirstThree (Reduced Frontier)
open Q81R5Partition123 (Covered123)
open Q81R5PartitionCofactor5 (Covered5)
open Q81R5PartitionDoubleRun (CoveredDoubleRun)

def CoveredPair (k : Nat) : Prop := k % 2^19 = 323585

def PendingLow (k : Nat) : Prop :=
  Q81R5PartitionDoubleRun.PendingLow k ∧ ¬ CoveredPair k

theorem covered_iff (k : Nat) :
    CoveredPair k ↔ ∃ h, k = 323585 + 2^19*h := by
  constructor
  · intro h
    exact ⟨k/2^19, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩
  · rintro ⟨h,rfl⟩
    unfold CoveredPair
    rw [Nat.add_mul_mod_self_left]

theorem disjoint {k : Nat} (h : CoveredPair k) :
    ¬ Covered123 k ∧ ¬ Covered5 k ∧ ¬ CoveredDoubleRun k := by
  obtain ⟨s,rfl⟩ := (covered_iff k).mp h
  unfold Covered123 Covered5 CoveredDoubleRun
  omega

theorem paid {k : Nat} (h : CoveredPair k) : PaidMeeting (N k) := by
  obtain ⟨s,rfl⟩ := (covered_iff k).mp h
  exact Q81R5PairDeficient.paid s

theorem physical_pending (s : Nat) :
    Q81R5PartitionDoubleRun.PendingLow (Q81R5PairDeficient.k s) := by
  have entire := compose (compose (compose
    (history (Q81R5PairDeficient.k s)).2 (Q81R5PairDeficient.first s))
    (Q81R5PairDeficient.second s)) (Q81R5PairDeficient.third s)
  have basic : Q81R5Partition.PendingLow (Q81R5PairDeficient.k s) :=
    Q81R5Partition.PendingLow.afterOne (b := 1) (c := 3) (by decide)
      (Q81R5PairDeficient.first s) (Q81R5PairDeficient.second s)
      (Q81R5PairDeficient.third s) (by simpa only [Nat.reduceAdd,
        Nat.reducePow, Nat.reduceMul] using entire)
  have out := disjoint (show CoveredPair (Q81R5PairDeficient.k s) from
    Q81R5PairDeficient.residue s)
  exact ⟨⟨⟨basic,out.1⟩,out.2.1⟩,out.2.2⟩

theorem pending_pair {k : Nat} (h : CoveredPair k) :
    Q81R5PartitionDoubleRun.PendingLow k ∧ PaidMeeting (N k) := by
  obtain ⟨s,rfl⟩ := (covered_iff k).mp h
  exact ⟨physical_pending s, Q81R5PairDeficient.paid s⟩

theorem partition (k : Nat) :
    PaidMeeting (N k) ∨ Reduced (N k) (Q k) ∨
      Frontier (N k) (Y k) 90 138 costY ∨ PendingLow k := by
  by_cases h : CoveredPair k
  · exact Or.inl (paid h)
  · rcases Q81R5PartitionDoubleRun.partition k with paid0 | reduced | frontier | pending
    · exact Or.inl paid0
    · exact Or.inr (Or.inl reduced)
    · exact Or.inr (Or.inr (Or.inl frontier))
    · exact Or.inr (Or.inr (Or.inr ⟨pending,h⟩))

end CollatzCharacterBridge.Q81R5PartitionPair
