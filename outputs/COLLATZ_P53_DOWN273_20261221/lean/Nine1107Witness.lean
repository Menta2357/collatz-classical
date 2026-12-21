import Nine1107Complete
namespace Nine1107Witness
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
private theorem depth4Only (h d : Nat) (e : 24013537950148964352=8^h*d) : h<5 := by
  by_cases hh : h<5
  · exact hh
  · have D : (32768:Nat) ∣ 24013537950148964352 := by
      refine ⟨8^(h-5)*d,?_⟩
      conv => lhs; rw [e,show h=5+(h-5) by omega,Nat.pow_add]
      change (32768*8^(h-5))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(32768:Nat) ∣ 24013537950148964352) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 38877 h d := by
  rintro h d ⟨_,e,g⟩
  change 24013537950148964352=8^h*d at e
  have limit := depth4Only h d e
  have ed : d=24013537950148964352/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 5, (9^z.val*(24013537950148964352/8^z.val))%32≠26 ∧
      (9^z.val*(24013537950148964352/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(24013537950148964352/8^h))%32≠26 at h0
  change (9^h*(24013537950148964352/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 1354042328498672 := by
  rintro ⟨n,h,j⟩
  have hn : n < 69 := by
    by_cases ng : n < 69
    · exact ng
    · have h' : (2:Nat)^69 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 590295810358705651712 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 69, ¬Joined 1354042328498672 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 1354042328498672 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 1354042328498672)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 1354042328498672 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 64
  · have h : (2:Nat)^k ≤ 2^64 := Nat.pow_le_pow_right (by decide) hk
    change 26651615151839362684 = 2^k at e
    omega
  · have h : (2:Nat)^65 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 26651615151839362684 = 2^k at e
    omega

theorem strictWitness : Pending (8518897731886941492307) ∧ ¬Added (8518897731886941492307) ∧
    (¬∃ t, 8518897731886941492307=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (8518897731886941492307) := by
  change Pending 8518897731886941492307 ∧ _
  refine ⟨Salida545875.activeA 1354042328498672,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=1354042328498672 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=1354042328498672 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 8518897731886941492307 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 8518897731886941492307 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 8518897731886941492307 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=8 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 8518897731886941492307 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 8518897731886941492307 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 8518897731886941492307 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=159241845 := by omega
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
    NineCRT.Cut 8518897731886941492307 ∧ Pending 8518897731886941492307 ∧ ¬Added 8518897731886941492307 ∧
    (¬∃ t, 8518897731886941492307=a t ∧ Power t) ∧ ¬GapSixDynamicUnion.Extra 8518897731886941492307 := by
  obtain ⟨p,ad,pw,old⟩ := strictWitness
  refine ⟨⟨38877,by unfold NineCRT.Bin NineCRT.D; decide,
     by unfold NineCRT.Tri NineCRT.idx; decide,by rfl⟩,p,ad,pw,?_⟩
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
end Nine1107Witness
