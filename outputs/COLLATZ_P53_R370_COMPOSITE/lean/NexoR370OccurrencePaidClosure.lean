import NexoR370OccurrenceColorPay
import NexoR370OccurrenceCheck
namespace NexoR370OccurrencePaidClosure
open Pruned370 NexoReserveMinimalOneArm NexoR370OccurrenceColorPay
open NexoR370OccurrenceExpansion NexoR370ParameterProjection
open Selector370Data R370RemProjection NexoRootMinimumPartition
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Paid (p q : Prog) : Prop := ∃ i : Fin 26,
  ((p=N (bank0 i) ∧ q=S (bank0 i)) ∨
   (p=N (bank1 i) ∧ q=S (bank1 i)) ∨
   (p=N (bank2 i) ∧ q=S (bank2 i)) ∨
   (p=N (bank3 i) ∧ q=S (bank3 i)))
theorem paidSound (p q : Prog) (v : Nat) (h : Paid p q) (bad : MinimalBad (p.eval v)) :
    Transfer (27*q.eval v) := by
  obtain ⟨i,H⟩:=h
  rcases H with H|H|H|H
  · rcases H with ⟨rfl,rfl⟩; exact paid0 i v bad
  · rcases H with ⟨rfl,rfl⟩; exact paid1 i v bad
  · rcases H with ⟨rfl,rfl⟩; exact paid2 i v bad
  · rcases H with ⟨rfl,rfl⟩; exact paid3 i v bad
def UnpaidProjected (s : Nat) : Prop :=
  ∃ p q, (p,q) ∈ occurrences ∧ ¬Paid p q ∧
    ∃ v, NexoRootMinimumRefine2.Candidate (p.eval v) ∧ s=q.eval v
theorem close (pay : ∀ s, UnpaidProjected s → Transfer (27*s)) :
    ∀ n, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n := by
  apply NexoRootMinimumRefine2.classicalClosure
  intro n cand bad
  have H := NexoR370BoundedWitness.min_phase n bad
  have eq : n=3+4*(n/4) := by omega
  apply excludeAt 3 4 partition rootTree R370RemProjection.matchOK checked
      R370RemProjection.rootTreeOK R370RemProjection.rootCovers (n/4) ?_
  · rwa [←eq]
  · intro s hs
    have Hs : NeededAt 3 4 partition rootTree n s := eq.symm ▸ hs
    obtain ⟨p,q,m,v,e₁,e₂⟩ := occur 3 4 partition rootTree n s NexoR370OccurrenceCheck.complete Hs
    by_cases h : Paid p q
    · rw [e₂]
      exact paidSound p q v h (e₁ ▸ bad)
    · exact pay _ ⟨p,q,m,h,v,e₁ ▸ cand,e₂⟩
#print axioms paidSound
#print axioms close
end NexoR370OccurrencePaidClosure
