import K2M52Net
namespace K2M52Active
open CentralBridge CollatzCharacterBridge.CoberturaInverted
abbrev Updated := K2M52Net.Next
def Remaining := Rest Updated
theorem preserve_all_cuts (j : Nat) : K2Delta140.Updated j → Updated j := Or.inl
theorem exact_delta (j : Nat) :
    (LiveNow j ∧ ¬K2Delta140.Updated j ∧ Updated j) ↔ j=500399958596721 :=
  K2M52Net.exact_delta j
theorem residual_iff (j : Nat) :
    (LiveNow j ∧ ¬Updated j) ↔ ((LiveNow j ∧ ¬K2Delta140.Updated j) ∧ j≠500399958596721) := by
  unfold Updated K2M52Net.Next K2M52Net.i
  simp only [not_or, and_assoc, ne_eq]
theorem remaining_iff : K2Delta140.Remaining ↔ Remaining := K2M52Net.remaining_iff
theorem restore : Remaining → K2Delta140.Remaining := remaining_iff.mpr
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Delta140.convergence_iff_remaining.trans remaining_iff
end K2M52Active
