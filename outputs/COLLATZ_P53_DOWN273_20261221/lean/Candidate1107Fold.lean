import GapSkewFastUnion
namespace Candidate1107Fold
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open Salida545875 (Pending Restricted a)
open Entrance1107 (Added Power)

abbrev CanPay (cut : Nat → Prop) : Prop :=
  ∀ i, cut i → Restricted i → Transfer i
def Rest (cut : Nat → Prop) : Prop := ∀ i, Pending i → ¬Added i →
  (¬∃ t, i=a t ∧ Power t) → ¬cut i → Transfer i

theorem union (P Q : Nat → Prop) (hP : CanPay P) (hQ : CanPay Q) :
    CanPay (fun i => P i ∨ Q i) := by
  intro i h ih
  exact h.elim (fun p => hP i p ih) (fun q => hQ i q ih)

theorem iff_remaining (cut : Nat → Prop) (pay : CanPay cut) :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Rest cut := by
  refine ⟨fun h i hp _ _ _ => Salida545875.scope.mp h i hp, ?_⟩
  intro ext
  apply Salida545875.scope.mpr
  have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Pending i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih i hR hp
    have ind : Restricted i := by
      intro j jp jd
      have low : newRank j<n := by unfold NewDown at jd; omega
      exact ih _ low _ rfl jp
    by_cases h : Added i
    · exact Entrance1107.pay h ind
    by_cases p : ∃ t, i=a t ∧ Power t
    · obtain ⟨t,rfl,ht⟩ := p
      exact Salida545875.viaExit _ ind (fun _ => Entrance1107.powerEntry ht)
    by_cases e : cut i
    · exact pay i e ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

theorem existing : CanPay GapSkewFastUnion.Extra := by
  intro i e ind
  rcases e with prev|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · rcases prev with p1|⟨t,rfl⟩
    · rcases p1 with p0|⟨pr,depth,t,mem,rfl⟩|⟨pr,depth,t,mem,rfl⟩
      · rcases p0 with ⟨t,rfl,g⟩|⟨t,rfl⟩|⟨t,rfl⟩
        · exact Entrada545875ExactFallback.finishWidened t g ind
        · exact CrossWidths.p4 t ind
        · exact CrossWidths.p7 t ind
      · exact CrossCRTWidths.pay3 pr depth t mem ind
      · exact CrossCRTWidths.pay60 pr depth t mem ind
    · exact Entrada545875Skew.close t ind
  · exact GapSkewFast103.cover729_3 t ind
  · exact GapSkewFast103.cover729_26 t ind
  · exact GapSkewFast103.cover729_60 t ind
  · exact GapSkewFastCover.cover799_3 t ind
  · exact GapSkewFastCover.cover799_26 t ind
  · exact GapSkewFastCover.cover799_60 t ind

#print axioms iff_remaining
#print axioms existing
end Candidate1107Fold
