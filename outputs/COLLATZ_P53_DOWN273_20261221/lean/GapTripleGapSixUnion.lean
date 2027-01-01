import GapTripleS8Union
import GapTripleBypassS8GapSix25
import GapTripleBypassS8GapSix26
namespace GapTripleGapSixUnion
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384




def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=44549047829246098652288083+66172653791614875287420928*t) ∨
  (∃ t : Nat, i=29844013653331681921750099+198517961374844625862262784*t) ∨
  (∃ t : Nat, i=154836804148604224131322963+595553884124533877586788352*t) ∨
  (∃ t : Nat, i=20768250372884502845871187+132345307583229750574841856*t) ∨
  (∃ t : Nat, i=33692596816559283175445587+132345307583229750574841856*t) ∨
  (∃ t : Nat, i=28005884381342379830432851+132345307583229750574841856*t) ∨
  (∃ t : Nat, i=138408523780199836690175059+397035922749689251724525568*t) ∨
  (∃ t : Nat, i=18987562640644866444907603+397035922749689251724525568*t) ∨
  (∃ t : Nat, i=277991465371887464249578579+397035922749689251724525568*t) ∨
  (∃ t : Nat, i=461919275650317004762010707+1191107768249067755173576704*t) ∨
  (∃ t : Nat, i=1136570160010140537965794387+1191107768249067755173576704*t) ∨
  (∃ t : Nat, i=601502217242004632321414227+1191107768249067755173576704*t)
def Extra (i : Nat) : Prop := GapTripleS8Union.Extra i ∨ Cut i
theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapTripleBypassS8GapSix25.cover8_3_0 t ih
  · exact GapTripleBypassS8GapSix25.cover8_26_1 t ih
  · exact GapTripleBypassS8GapSix25.cover8_60_2 t ih
  · exact GapTripleBypassS8GapSix26.cover8_3_0 t ih
  · exact GapTripleBypassS8GapSix26.cover8_3_1 t ih
  · exact GapTripleBypassS8GapSix26.cover8_3_2 t ih
  · exact GapTripleBypassS8GapSix26.cover8_26_3 t ih
  · exact GapTripleBypassS8GapSix26.cover8_26_4 t ih
  · exact GapTripleBypassS8GapSix26.cover8_26_5 t ih
  · exact GapTripleBypassS8GapSix26.cover8_60_6 t ih
  · exact GapTripleBypassS8GapSix26.cover8_60_7 t ih
  · exact GapTripleBypassS8GapSix26.cover8_60_8 t ih
theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) GapTripleUnion.pay) GapTripleBypassUnion.pay) GapTripleTransportUnion.pay) GapTripleS8Union.pay) pay)
private theorem depth4Only (h d : Nat) (e : 125577308750441531019264=8^h*d) : h<5 := by
  by_cases hh : h<5
  · exact hh
  · have D : (32768:Nat) ∣ 125577308750441531019264 := by
      refine ⟨8^(h-5)*d,?_⟩
      conv => lhs; rw [e,show h=5+(h-5) by omega,Nat.pow_add]
      change (32768*8^(h-5))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(32768:Nat) ∣ 125577308750441531019264) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 203306973 h d := by
  rintro h d ⟨_,e,g⟩
  change 125577308750441531019264=8^h*d at e
  have limit := depth4Only h d e
  have ed : d=125577308750441531019264/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 5, (9^z.val*(125577308750441531019264/8^z.val))%32≠26 ∧
      (9^z.val*(125577308750441531019264/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(125577308750441531019264/8^h))%32≠26 at h0
  change (9^h*(125577308750441531019264/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 7080880455850934768 := by
  rintro ⟨n,h,j⟩
  have hn : n < 64 := by
    by_cases ng : n < 64
    · exact ng
    · have h' : (2:Nat)^64 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 18446744073709551616 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 64, ¬Joined 7080880455850934768 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 7080880455850934768 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 7080880455850934768)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 7080880455850934768 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 76
  · have h : (2:Nat)^k ≤ 2^76 := Nat.pow_le_pow_right (by decide) hk
    change 139372970012513949040252 = 2^k at e
    omega
  · have h : (2:Nat)^77 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 139372970012513949040252 = 2^k at e
    omega

theorem strictWitness : Pending (44549047829246098652288083) ∧ ¬Added (44549047829246098652288083) ∧
    (¬∃ t, 44549047829246098652288083=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (44549047829246098652288083) := by
  change Pending 44549047829246098652288083 ∧ _
  refine ⟨Salida545875.activeA 7080880455850934768,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=7080880455850934768 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=7080880455850934768 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 44549047829246098652288083 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 44549047829246098652288083 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 44549047829246098652288083 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=44120 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 44549047829246098652288083 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 44549047829246098652288083 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 44549047829246098652288083 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=832745363061 := by omega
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









theorem strict : Extra 44549047829246098652288083 ∧ Pending 44549047829246098652288083 ∧
    ¬Added 44549047829246098652288083 ∧ (¬∃ t, 44549047829246098652288083=a t ∧ Power t) ∧ ¬GapTripleS8Union.Extra 44549047829246098652288083 := by
  obtain ⟨p,ad,pw,old⟩ := strictWitness
  refine ⟨Or.inr (Or.inl ⟨0,by decide⟩),p,ad,pw,?_⟩
  rintro ((((ex|ex)|ex)|ex)|ex)
  · exact old ex
  · rcases ex with ⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
#print axioms iff_remaining
#print axioms strict
end GapTripleGapSixUnion
