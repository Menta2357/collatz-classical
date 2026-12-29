import Anchor7H94FreshLatest
namespace R370Anchor7H94
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370Y58_7046.Updated
def Cut (i : Nat) : Prop := ∃ v : Nat, i=NexoAnchor7H94.O94.at v
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (ih : ∀ j, LiveNow j → ¬Prior j → newRank j < newRank i → Transfer j) : Transfer i := by
  rcases updated with hit | ⟨v,rfl⟩
  · exact (old hit).elim
  · apply NexoAnchor7H94.transferH94 v
    intro j lj oj down
    apply ih j lj oj
    omega
theorem remaining_iff : R370Y58_7046.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro rem
    have pay : ∀ r : Nat, ∀ i, newRank i=r → LiveNow i → ¬Prior i → Transfer i := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro i eq live old
        by_cases hit : Updated i
        · exact localPay i live old hit (fun j lj oj down => ih (newRank j) (by omega) j rfl lj oj)
        · exact rem i live hit
    exact fun i live outside => pay (newRank i) i rfl live outside
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Y58_7046.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,old,hit|cut⟩
    · exact (old hit).elim
    · exact ⟨live,old,cut⟩
  · rintro ⟨live,old,cut⟩
    exact ⟨live,old,.inr cut⟩
theorem witness : Added (NexoAnchor7H94.O94.at 4) := by
  rw [← NexoAnchor7H94FreshLatest.originEq]
  exact ⟨NexoAnchor7H94FreshLatest.fresh.1,NexoAnchor7H94FreshLatest.fresh.2,
    ⟨4,NexoAnchor7H94FreshLatest.originEq⟩⟩
end R370Anchor7H94
#check R370Anchor7H94.exact_delta
#print axioms R370Anchor7H94.localPay
#print axioms R370Anchor7H94.convergence_iff_remaining
#print axioms R370Anchor7H94.witness
