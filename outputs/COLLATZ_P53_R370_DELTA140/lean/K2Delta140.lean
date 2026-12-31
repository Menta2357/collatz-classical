import NexoDelta140

namespace K2Delta140
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open NexoUnion135 (Local Both)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
abbrev Prior := K2Union120.Updated
def Updated (i : Nat) := Prior i ∨ Local i
def Added (i : Nat) := LiveNow i ∧ ¬Prior i ∧ Local i
def Remaining := Rest Updated

theorem preserve_all_cuts (i : Nat) : Prior i → Updated i := Or.inl
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ (LiveNow i ∧ ¬Prior i ∧ Local i) := by
  constructor
  · rintro ⟨li,off,h⟩
    exact ⟨li,off,h.resolve_left off⟩
  · rintro ⟨li,off,h⟩
    exact ⟨li,off,.inr h⟩
theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ ((LiveNow i ∧ ¬Prior i) ∧ ¬Local i) := by
  unfold Updated
  simp only [not_or,and_assoc]
theorem union_iff (i : Nat) : Updated i ↔ K2Golden149.Updated i ∨ Both i := by
  unfold Updated Prior Both
  rw [K2Union120.union_iff, or_assoc]
theorem rest_iff : Remaining ↔ NexoUnion135.Remaining := by
  constructor
  · intro h i li off
    exact h i li (fun p => off ((union_iff i).mp p))
  · intro h i li off
    exact h i li (fun p => off ((union_iff i).mpr p))
theorem remaining_iff : K2Union120.Remaining ↔ Remaining :=
  K2Union120.rest_iff.trans (NexoUnion135.remaining_iff.trans rest_iff.symm)
theorem restore : Remaining → K2Union120.Remaining := remaining_iff.mpr
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  NexoDelta140.reduction.trans rest_iff.symm
theorem witness (t : Nat) : Added (K2Fresh137.I t) := NexoDelta140.delta t
theorem infinite_delta : ∃ f : Nat → Nat, Function.Injective f ∧ ∀ t, Added (f t) :=
  ⟨K2Fresh137.I,K2Fresh137.injective,witness⟩
end K2Delta140
