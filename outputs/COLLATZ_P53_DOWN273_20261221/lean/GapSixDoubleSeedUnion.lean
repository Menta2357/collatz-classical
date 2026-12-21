import GapTripleGapSixUnion
import GapSixDoubleSeed
namespace GapSixDoubleSeedUnion
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384





def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=471569454328260840741426259+529381230332919002299367424*t) ∨
  (∃ t : Nat, i=1118590958068495176885097555+1588143690998757006898102272*t) ∨
  (∃ t : Nat, i=648029864439233841507882067+4764431072996271020694306816*t)
def Extra (i : Nat) : Prop := GapTripleGapSixUnion.Extra i ∨ Cut i
theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapSixDoubleSeed.cover8_3_0 t ih
  · exact GapSixDoubleSeed.cover8_26_1 t ih
  · exact GapSixDoubleSeed.cover8_60_2 t ih
theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) GapTripleUnion.pay) GapTripleBypassUnion.pay) GapTripleTransportUnion.pay) GapTripleS8Union.pay) GapTripleGapSixUnion.pay) pay)
private theorem depth4Only (h d : Nat) (e : 1329285940979883754622976=8^h*d) : h<5 := by
  by_cases hh : h<5
  · exact hh
  · have D : (32768:Nat) ∣ 1329285940979883754622976 := by
      refine ⟨8^(h-5)*d,?_⟩
      conv => lhs; rw [e,show h=5+(h-5) by omega,Nat.pow_add]
      change (32768*8^(h-5))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(32768:Nat) ∣ 1329285940979883754622976) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 2152085469 h d := by
  rintro h d ⟨_,e,g⟩
  change 1329285940979883754622976=8^h*d at e
  have limit := depth4Only h d e
  have ed : d=1329285940979883754622976/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 5, (9^z.val*(1329285940979883754622976/8^z.val))%32≠26 ∧
      (9^z.val*(1329285940979883754622976/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(1329285940979883754622976/8^h))%32≠26 at h0
  change (9^h*(1329285940979883754622976/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 74953946165762081264 := by
  rintro ⟨n,h,j⟩
  have hn : n < 68 := by
    by_cases ng : n < 68
    · exact ng
    · have h' : (2:Nat)^68 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 295147905179352825856 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 68, ¬Joined 74953946165762081264 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 74953946165762081264 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 74953946165762081264)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 74953946165762081264 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 80
  · have h : (2:Nat)^k ≤ 2^80 := Nat.pow_le_pow_right (by decide) hk
    change 1475318522380695045521020 = 2^k at e
    omega
  · have h : (2:Nat)^81 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 1475318522380695045521020 = 2^k at e
    omega

theorem strictWitness : Pending (471569454328260840741426259) ∧ ¬Added (471569454328260840741426259) ∧
    (¬∃ t, 471569454328260840741426259=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (471569454328260840741426259) := by
  change Pending 471569454328260840741426259 ∧ _
  refine ⟨Salida545875.activeA 74953946165762081264,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=74953946165762081264 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=74953946165762081264 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 471569454328260840741426259 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 471569454328260840741426259 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 471569454328260840741426259 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=467032 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 471569454328260840741426259 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 471569454328260840741426259 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 471569454328260840741426259 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=8814942082677 := by omega
        subst t
        revert g
        decide +kernel
      · unfold CrossWidths.ind at ht
        omega
      · unfold CrossWidths.ind at ht
        omega
    · unfold CrossCRTWidths.ind3 at ht
      omega
    · unfold CrossCRTWidths.ind60 at ht
      omega










theorem strict : Extra 471569454328260840741426259 ∧ Pending 471569454328260840741426259 ∧
    ¬Added 471569454328260840741426259 ∧ (¬∃ t, 471569454328260840741426259=a t ∧ Power t) ∧ ¬GapTripleGapSixUnion.Extra 471569454328260840741426259 := by
  obtain ⟨p,ad,pw,old⟩ := strictWitness
  refine ⟨Or.inr (Or.inl ⟨0,by decide⟩),p,ad,pw,?_⟩
  rintro (((((ex|ex)|ex)|ex)|ex)|ex)
  · exact old ex
  · rcases ex with ⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
#print axioms iff_remaining
#print axioms strict
end GapSixDoubleSeedUnion
