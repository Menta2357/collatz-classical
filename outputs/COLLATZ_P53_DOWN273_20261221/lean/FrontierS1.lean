import Nine1107Complete
namespace FrontierS1
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
private theorem depth4Only (h d : Nat) (e : 123631903302823936512=8^h*d) : h<5 := by
  by_cases hh : h<5
  · exact hh
  · have D : (32768:Nat) ∣ 123631903302823936512 := by
      refine ⟨8^(h-5)*d,?_⟩
      conv => lhs; rw [e,show h=5+(h-5) by omega,Nat.pow_add]
      change (32768*8^(h-5))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(32768:Nat) ∣ 123631903302823936512) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 200157 h d := by
  rintro h d ⟨_,e,g⟩
  change 123631903302823936512=8^h*d at e
  have limit := depth4Only h d e
  have ed : d=123631903302823936512/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 5, (9^z.val*(123631903302823936512/8^z.val))%32≠26 ∧
      (9^z.val*(123631903302823936512/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(123631903302823936512/8^h))%32≠26 at h0
  change (9^h*(123631903302823936512/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 6971185610899952 := by
  rintro ⟨n,h,j⟩
  have hn : n < 69 := by
    by_cases ng : n < 69
    · exact ng
    · have h' : (2:Nat)^69 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 590295810358705651712 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 69, ¬Joined 6971185610899952 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 6971185610899952 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 6971185610899952)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 6971185610899952 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 66
  · have h : (2:Nat)^k ≤ 2^66 := Nat.pow_le_pow_right (by decide) hk
    change 137213846379343756924 = 2^k at e
    omega
  · have h : (2:Nat)^67 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 137213846379343756924 = 2^k at e
    omega

theorem strictWitness : Pending (43858907538810168955987) ∧ ¬Added (43858907538810168955987) ∧
    (¬∃ t, 43858907538810168955987=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (43858907538810168955987) := by
  change Pending 43858907538810168955987 ∧ _
  refine ⟨Salida545875.activeA 6971185610899952,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=6971185610899952 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=6971185610899952 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 43858907538810168955987 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 43858907538810168955987 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 43858907538810168955987 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=43 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 43858907538810168955987 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 43858907538810168955987 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 43858907538810168955987 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=819844725 := by omega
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











theorem strict :
    (¬NineCRT.Cut 43858907538810168955987) ∧ Pending 43858907538810168955987 ∧ ¬Added 43858907538810168955987 ∧
    (¬∃ t, 43858907538810168955987=a t ∧ Power t) ∧ ¬GapSixDynamicUnion.Extra 43858907538810168955987 := by
  obtain ⟨p,ad,pw,old⟩ := strictWitness
  refine ⟨?_,p,ad,pw,?_⟩
  · rintro ⟨v,hb,_,he⟩
    have e : v = 200157 := by unfold NineCRT.origin NineCRT.idx at he; omega
    subst v
    have hn : ¬NineCRT.Bin 200157 := by unfold NineCRT.Bin NineCRT.D; decide +kernel
    exact hn hb
  rintro (((((((ex|ex)|ex)|ex)|ex)|ex)|ex)|ex)
  · exact old ex
  · rcases ex with ⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x,_⟩|⟨t,x,_⟩|⟨t,x,_⟩ <;> omega
#print axioms strict
end FrontierS1
