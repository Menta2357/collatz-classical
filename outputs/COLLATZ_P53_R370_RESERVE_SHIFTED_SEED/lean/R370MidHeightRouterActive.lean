import NexoTernaryMidHeightRouter
import R370OddTernaryInverseActive
namespace R370MidHeightRouterActive
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open NexoTernaryMidHeightRouter
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370OddTernaryInverseActive.Updated
def Cut (i : Nat) : Prop := ∃ p : Route, Good p ∧ ∃ v, i=(O p).at v
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (ih : ∀ j, LiveNow j → ¬Prior j → newRank j < newRank i → Transfer j) : Transfer i := by
  have get : ShadowBurdaRational13Strict.StrictGet i :=
    NexoStrictLegacyBridge.getHistorical (NexoStrictCone.restore R370Anchor7Height63.localPay
      (NexoStrictCone.restore R370BurdaStrictJoint.localPay (NexoStrictCone.restore R370BurdaQ5.localPay
        (NexoStrictCone.restore R370232Direct33Active.localPay (NexoStrictCone.restore R370Scale2RouterActive.localPay
          (NexoStrictCone.restore R370OddTernaryInverseActive.localPay ih))))))
  rcases updated with hit | ⟨p,ok,v,rfl⟩
  · exact (old hit).elim
  · exact NexoTernaryMidHeightRouter.pay p v ok get
theorem remaining_iff : R370OddTernaryInverseActive.Remaining ↔ Remaining := by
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
  R370OddTernaryInverseActive.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,old,hit|cut⟩
    · exact (old hit).elim
    · exact ⟨live,old,cut⟩
  · rintro ⟨live,old,cut⟩
    exact ⟨live,old,.inr cut⟩
#print axioms localPay
#print axioms remaining_iff
#print axioms convergence_iff_remaining
#print axioms exact_delta
end R370MidHeightRouterActive
