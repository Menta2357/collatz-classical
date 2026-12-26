import ShadowBurdaDyadicGapCenterSwitchV2
namespace ShadowBurdaDyadicGapCenterCycleV2
open TerrasClock
open ShadowBurdaDyadicGapMixedGrowthV2 (M)
open ShadowBurdaDyadicGapMixedValuationV2 (center)
open ShadowBurdaDyadicGapCenterSwitchV2 (centerB)
set_option maxHeartbeats 5000000
def AState (p : Nat) : Prop :=
  p%M=14838 ∧ center p%2^27=2^26 ∧ centerB p%8192=4096
def BState (p : Nat) : Prop :=
  p%M=2550 ∧ centerB p%2^27=2^26 ∧ center p%8192=4096
def pA : Nat := 1518990014966
def qA : Nat := 1824846219766
def pB : Nat := 2195152931318
def qB : Nat := 2637157906934
theorem edgeAB : AState pA ∧ BState qA ∧ orbit pA 14=qA ∧ orbit (pA+3) 14=qA+3 := by
  unfold AState BState pA qA
  decide +kernel
theorem edgeBA : BState pB ∧ AState qB ∧ orbit pB 14=qB ∧ orbit (pB+3) 14=qB+3 := by
  unfold AState BState pB qB
  decide +kernel
theorem noRank (ρ : Nat → Nat)
    (sameA : ∀ p q, AState p → AState q → ρ p=ρ q)
    (sameB : ∀ p q, BState p → BState q → ρ p=ρ q)
    (decrease : ∀ p, AState p ∨ BState p → ρ (orbit p 14)<ρ p) : False := by
  obtain ⟨PA,QA,L,_⟩ := edgeAB
  obtain ⟨PB,QB,R,_⟩ := edgeBA
  have H := decrease pA (Or.inl PA)
  have J := decrease pB (Or.inr PB)
  rw [L] at H
  rw [R] at J
  have X := sameA pA qB PA QB
  have Y := sameB pB qA PB QA
  omega
end ShadowBurdaDyadicGapCenterCycleV2
