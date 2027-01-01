import NexoBurda1189Latest
namespace R370BurdaQ5
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370BurdaStrictJoint.Updated
def Cut := NexoBurdaQ5.Guard
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (ih : ∀ j, LiveNow j → ¬Prior j → newRank j < newRank i → Transfer j) : Transfer i := by
  have get : ShadowBurdaRational13Strict.StrictGet i :=
    NexoStrictLegacyBridge.getHistorical (NexoStrictCone.restore R370Anchor7Height63.localPay
      (NexoStrictCone.restore R370BurdaStrictJoint.localPay ih))
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact NexoBurdaQ5.transfer i hit get
theorem remaining_iff : R370BurdaStrictJoint.Remaining ↔ Remaining := by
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
  R370BurdaStrictJoint.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,old,hit|cut⟩
    · exact (old hit).elim
    · exact ⟨live,old,cut⟩
  · rintro ⟨live,old,cut⟩
    exact ⟨live,old,.inr cut⟩
theorem witness : Added NexoBurda1189Fresh.i :=
  ⟨NexoBurda1189Latest.fresh1189.1,NexoBurda1189Latest.fresh1189.2,NexoBurda1189Fresh.hit⟩
end R370BurdaQ5
#print axioms R370BurdaQ5.localPay
#print axioms R370BurdaQ5.remaining_iff
#print axioms R370BurdaQ5.convergence_iff_remaining
#print axioms R370BurdaQ5.exact_delta

#print axioms R370BurdaQ5.witness
