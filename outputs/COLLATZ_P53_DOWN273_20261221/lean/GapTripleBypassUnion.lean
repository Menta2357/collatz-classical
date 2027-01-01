import GapTripleUnion
import GapTripleEarlyBypass
namespace GapTripleBypassUnion
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=12557755995535310345299+258486928873495606591488*t) ∨
  (∃ t : Nat, i=558252383617359368705107+775460786620486819774464*t) ∨
  (∃ t : Nat, i=1477317019612010414363731+2326382359861460459323392*t)

def Extra (i : Nat) : Prop := GapTripleUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapTripleEarlyBypass.cover3 t ih
  · exact GapTripleEarlyBypass.cover26 t ih
  · exact GapTripleEarlyBypass.cover60 t ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) GapTripleUnion.pay) pay)

private theorem depth3Only (h d : Nat) (e : 35398493990454675456=8^h*d) : h<4 := by
  by_cases hh : h<4
  · exact hh
  · have D : (4096:Nat) ∣ 35398493990454675456 := by
      refine ⟨8^(h-4)*d,?_⟩
      conv => lhs; rw [e,show h=4+(h-4) by omega,Nat.pow_add]
      change (4096*8^(h-4))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(4096:Nat) ∣ 35398493990454675456) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 57309 h d := by
  rintro h d ⟨_,e,g⟩
  change 35398493990454675456=8^h*d at e
  have limit := depth3Only h d e
  have ed : d=35398493990454675456/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 4, (9^z.val*(35398493990454675456/8^z.val))%32≠26 ∧
      (9^z.val*(35398493990454675456/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(35398493990454675456/8^h))%32≠26 at h0
  change (9^h*(35398493990454675456/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 1996001560773104 := by
  rintro ⟨n,h,j⟩
  have hn : n < 52 := by
    by_cases ng : n < 52
    · exact ng
    · have h' : (2:Nat)^52 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 4503599627370496 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 52, ¬Joined 1996001560773104 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 1996001560773104 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 1996001560773104)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 1996001560773104 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 65
  · have h : (2:Nat)^k ≤ 2^65 := Nat.pow_le_pow_right (by decide) hk
    change 39287298720697007740 = 2^k at e
    omega
  · have h : (2:Nat)^66 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 39287298720697007740 = 2^k at e
    omega

theorem strictWitness : Pending (12557755995535310345299) ∧ ¬Added (12557755995535310345299) ∧
    (¬∃ t, 12557755995535310345299=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (12557755995535310345299) := by
  change Pending 12557755995535310345299 ∧ _
  refine ⟨Salida545875.activeA 1996001560773104,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=1996001560773104 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=1996001560773104 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 12557755995535310345299 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 12557755995535310345299 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 12557755995535310345299 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=12 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 12557755995535310345299 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 12557755995535310345299 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 12557755995535310345299 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=234739317 := by omega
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






theorem rejectsDirect (h d z : Nat)
    (e : 113403085484068909008=2^h*d) (g : 3^h*d=4*z+3) : False := by
  have hh : h<5 := by
    by_cases small : h<5
    · exact small
    · have H : (32:Nat) ∣ 113403085484068909008 := by
        refine ⟨2^(h-5)*d,?_⟩
        conv => lhs; rw [e,show h=5+(h-5) by omega,Nat.pow_add]
        change (32*2^(h-5))*d=_
        ac_rfl
      exact False.elim ((by decide : ¬(32:Nat) ∣ 113403085484068909008) H)
  have hd : d=113403085484068909008/2^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<2))).symm
  have H : ∀ i : Fin 5, (3^i.val*(113403085484068909008/2^i.val))%4≠3 := by decide +kernel
  exact H ⟨h,hh⟩ (by rw [←hd,g]; omega)

theorem strict : Extra 12557755995535310345299 ∧ Pending 12557755995535310345299 ∧
    ¬Added 12557755995535310345299 ∧
    (¬∃ t, 12557755995535310345299=a t ∧ Power t) ∧ ¬GapTripleUnion.Extra 12557755995535310345299 := by
  obtain ⟨p,ad,pw,old⟩ := strictWitness
  refine ⟨Or.inr (Or.inl ⟨0,by decide⟩),p,ad,pw,?_⟩
  intro ex
  rcases ex with ex | ex
  · exact old ex
  · rcases ex with ⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩
    all_goals try omega
    have ht : t=0 := by omega
    subst t
    exact rejectsDirect h d z e g
#print axioms iff_remaining
#print axioms strict
end GapTripleBypassUnion
