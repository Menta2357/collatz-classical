import GapFiveAdaptiveUnion
import GapFiveTwoEarly
import GapFiveHeightGate

namespace GapFiveTwoUnion

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=441181204590203786323+64621732218373901647872*t) ∨
  (∃ t : Nat, i=158405415516170852258899+193865196655121704943616*t) ∨
  ∃ t : Nat, i=495874461545456783086675+581595589965365114830848*t
def Extra (i : Nat) : Prop := GapFiveAdaptiveUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapFiveTwoEarly.cover3 t ih
  · exact GapFiveTwoEarly.cover26 t ih
  · exact GapFiveTwoEarly.cover60 t ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) pay)

private theorem depth5Only (h d : Nat) (e : 1243625869537542144=8^h*d) : h<6 := by
  by_cases hh : h<6
  · exact hh
  · have D : (262144:Nat) ∣ 1243625869537542144 := by
      refine ⟨8^(h-6)*d,?_⟩
      conv => lhs; rw [e,show h=6+(h-6) by omega,Nat.pow_add]
      change (262144*8^(h-6))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(262144:Nat) ∣ 1243625869537542144) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 2013 h d := by
  rintro h d ⟨_,e,g⟩
  change 1243625869537542144=8^h*d at e
  have limit := depth5Only h d e
  have ed : d=1243625869537542144/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 6, (9^z.val*(1243625869537542144/8^z.val))%32≠26 ∧
      (9^z.val*(1243625869537542144/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(1243625869537542144/8^h))%32≠26 at h0
  change (9^h*(1243625869537542144/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 70123863949808 := by
  rintro ⟨n,h,j⟩
  have hn : n < 47 := by
    by_cases ng : n < 47
    · exact ng
    · have h' : (2:Nat)^47 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 140737488355328 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 47, ¬Joined 70123863949808 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 70123863949808 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 70123863949808)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 70123863949808 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 60
  · have h : (2:Nat)^k ≤ 2^60 := Nat.pow_le_pow_right (by decide) hk
    change 1380248014124072572 = 2^k at e
    omega
  · have h : (2:Nat)^61 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 1380248014124072572 = 2^k at e
    omega

theorem strictWitness : Pending (441181204590203786323) ∧ ¬Added (441181204590203786323) ∧
    (¬∃ t, 441181204590203786323=a t ∧ Power t) ∧ ¬GapFiveAdaptiveUnion.Extra (441181204590203786323) := by
  change Pending 441181204590203786323 ∧ _
  refine ⟨Salida545875.activeA 70123863949808,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=70123863949808 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=70123863949808 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev : GapFiveUnion.Extra 441181204590203786323 := by
      rcases prior with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=0 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 441181204590203786323 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 441181204590203786323 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 441181204590203786323 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=8246901 := by omega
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





theorem strict : Extra 441181204590203786323 ∧ Pending 441181204590203786323 ∧ ¬Added 441181204590203786323 ∧
    (¬∃ t, 441181204590203786323=a t ∧ Power t) ∧ ¬GapFiveAdaptiveUnion.Extra 441181204590203786323 :=
  ⟨Or.inr (Or.inl ⟨0,by decide⟩),strictWitness⟩
#print axioms iff_remaining
#print axioms strict
end GapFiveTwoUnion
