import R370Anchor7Height63
import BurdaStrict127Delta
import ShadowBurdaRational13StrictLowNet
namespace R370BurdaStrictJoint
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370Anchor7Height63.Updated
def Cut (i : Nat) : Prop := ShadowBurdaRational13StrictLowNet.Guard i ∨ BurdaStrict127Delta.Added i
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (ih : ∀ j, LiveNow j → ¬Prior j → newRank j < newRank i → Transfer j) : Transfer i := by
  have get : ShadowBurdaRational13Strict.StrictGet i :=
    NexoStrictLegacyBridge.getHistorical (NexoStrictCone.restore R370Anchor7Height63.localPay ih)
  rcases updated with hit | hit | hit
  · exact (old hit).elim
  · obtain ⟨_,_,_,_,_,_,_,_,_,pay⟩ := ShadowBurdaRational13StrictLowNet.net i hit
    exact pay get
  · exact BurdaStrict127Delta.paid i hit get
theorem remaining_iff : R370Anchor7Height63.Remaining ↔ Remaining := by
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
  R370Anchor7Height63.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,old,hit|cut⟩
    · exact (old hit).elim
    · exact ⟨live,old,cut⟩
  · rintro ⟨live,old,cut⟩
    exact ⟨live,old,.inr cut⟩
end R370BurdaStrictJoint
#print axioms R370BurdaStrictJoint.localPay
#print axioms R370BurdaStrictJoint.remaining_iff
#print axioms R370BurdaStrictJoint.convergence_iff_remaining
#print axioms R370BurdaStrictJoint.exact_delta
