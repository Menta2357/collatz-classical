import Anchor7Height69
import Anchor7H95FreshLatest
namespace R370Anchor7Height69
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370Anchor7H94.Updated
def Cut (i : Nat) : Prop := ∃ v z : Nat, i=NexoAnchor7Height.O.at v ∧
  0<z ∧ NexoAnchor7Height.M v=4^69*z
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (ih : ∀ j, LiveNow j → ¬Prior j → newRank j < newRank i → Transfer j) : Transfer i := by
  rcases updated with hit | ⟨v,z,rfl,hz,hm⟩
  · exact (old hit).elim
  · apply NexoAnchor7Height69.allTransfer v 0 z hz hm
    apply NexoLegacyConeBridge.getHistorical
    apply NexoConeRestore.restore R370Anchor7H94.localPay
    intro j lj oj down
    apply ih j lj oj
    omega
theorem remaining_iff : R370Anchor7H94.Remaining ↔ Remaining := by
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
  R370Anchor7H94.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,old,hit|cut⟩
    · exact (old hit).elim
    · exact ⟨live,old,cut⟩
  · rintro ⟨live,old,cut⟩
    exact ⟨live,old,.inr cut⟩
theorem cutIff (i : Nat) : Cut i ↔ ∃ v : Nat, i=NexoAnchor7Height.O.at v ∧
    NexoAnchor7Height.M v % 4^69=0 := by
  constructor
  · rintro ⟨v,z,he,_,hm⟩
    exact ⟨v,he,by rw [hm,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]⟩
  · rintro ⟨v,he,hm⟩
    obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero hm
    have pos : 0<z := by
      by_cases z0 : z=0
      · rw [z0,Nat.mul_zero] at hz
        unfold NexoAnchor7Height.M NexoPhase1021Gap15Direct.M at hz
        omega
      · omega
    exact ⟨v,z,he,pos,hz⟩
theorem witness : Added NexoAnchor7H95Fresh102.i := by
  refine ⟨NexoAnchor7H95FreshLatest.fresh95.1,NexoAnchor7H95FreshLatest.fresh95.2,?_⟩
  exact ⟨5192852341002435732298050642278919170454182520780093008936462364419814709410268282,2639978402048146178615449911759485270050734080,by decide +kernel,by decide,by decide +kernel⟩
end R370Anchor7Height69
#print axioms R370Anchor7Height69.localPay
#print axioms R370Anchor7Height69.remaining_iff
#print axioms R370Anchor7Height69.convergence_iff_remaining
#print axioms R370Anchor7Height69.exact_delta
#print axioms R370Anchor7Height69.witness
