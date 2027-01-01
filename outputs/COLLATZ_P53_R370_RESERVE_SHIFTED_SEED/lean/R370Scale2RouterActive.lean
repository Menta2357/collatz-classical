import NexoR370Scale2Router
import R370232Direct33Active
namespace R370Scale2RouterActive
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open JointGate92V7Last22Guard (AvoidGate)
open NexoR370Scale2Router (O K routes Good Route)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370232Direct33Active.Updated
def Cut (i : Nat) : Prop := ∃ p∈routes, ∃ r<27, Good p r ∧ ∃ v, i=(O p r).at v
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (ih : ∀ j, LiveNow j → ¬Prior j → newRank j < newRank i → Transfer j) : Transfer i := by
  have get : ShadowBurdaRational13Strict.StrictGet i :=
    NexoStrictLegacyBridge.getHistorical (NexoStrictCone.restore R370Anchor7Height63.localPay
      (NexoStrictCone.restore R370BurdaStrictJoint.localPay (NexoStrictCone.restore R370BurdaQ5.localPay (NexoStrictCone.restore R370232Direct33Active.localPay ih))))
  rcases updated with hit | ⟨p,hp,r,hr,ok,v,rfl⟩
  · exact (old hit).elim
  · exact NexoR370Scale2Router.pay p r v ok get
theorem remaining_iff : R370232Direct33Active.Remaining ↔ Remaining := by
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
  R370232Direct33Active.convergence_iff_remaining.trans remaining_iff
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
end R370Scale2RouterActive
