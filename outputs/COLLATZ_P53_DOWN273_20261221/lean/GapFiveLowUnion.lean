import GapFiveTwoUnion
import GapFiveLowCover
import GapFiveTwoEarly
import GapFiveHeightGate

namespace GapFiveLowUnion

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=4480039468238572639315+64621732218373901647872*t) ∨
    (∃ t : Nat, i=97822541561445319464019+193865196655121704943616*t) ∨
    (∃ t : Nat, i=241426390935609545348179+581595589965365114830848*t) ∨
    (∃ t : Nat, i=48907480368370630022227+64621732218373901647872*t) ∨
    (∃ t : Nat, i=13006518024829573551187+193865196655121704943616*t) ∨
    (∃ t : Nat, i=350475564054115504378963+581595589965365114830848*t) ∨
    (∃ t : Nat, i=28713189050128785757267+64621732218373901647872*t) ∨
    (∃ t : Nat, i=122055691143335532581971+193865196655121704943616*t) ∨
    (∃ t : Nat, i=459524737172621463409747+581595589965365114830848*t) ∨
    (∃ t : Nat, i=32752047313777154610259+64621732218373901647872*t) ∨
    (∃ t : Nat, i=61472817188609999787091+193865196655121704943616*t) ∨
    (∃ t : Nat, i=205076666562774225671251+581595589965365114830848*t) ∨
    (∃ t : Nat, i=36790905577425523463251+64621732218373901647872*t) ∨
    (∃ t : Nat, i=889943233884466992211+193865196655121704943616*t) ∨
    (∃ t : Nat, i=532224185918292102763603+581595589965365114830848*t) ∨
    (∃ t : Nat, i=16596614259183679198291+64621732218373901647872*t) ∨
    (∃ t : Nat, i=109939116352390426022995+193865196655121704943616*t) ∨
    (∃ t : Nat, i=59677769071432946963539+581595589965365114830848*t)
def Extra (i : Nat) : Prop := GapFiveTwoUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapFiveLowCover.cover12_3 t ih
  · exact GapFiveLowCover.cover12_26 t ih
  · exact GapFiveLowCover.cover12_60 t ih
  · exact GapFiveLowCover.cover16_3 t ih
  · exact GapFiveLowCover.cover16_26 t ih
  · exact GapFiveLowCover.cover16_60 t ih
  · exact GapFiveLowCover.cover20_3 t ih
  · exact GapFiveLowCover.cover20_26 t ih
  · exact GapFiveLowCover.cover20_60 t ih
  · exact GapFiveLowCover.cover32_3 t ih
  · exact GapFiveLowCover.cover32_26 t ih
  · exact GapFiveLowCover.cover32_60 t ih
  · exact GapFiveLowCover.cover44_3 t ih
  · exact GapFiveLowCover.cover44_26 t ih
  · exact GapFiveLowCover.cover44_60 t ih
  · exact GapFiveLowCover.cover48_3 t ih
  · exact GapFiveLowCover.cover48_26 t ih
  · exact GapFiveLowCover.cover48_60 t ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) pay)

private theorem depth3Only (h d : Nat) (e : 12628581909843253248=8^h*d) : h<4 := by
  by_cases hh : h<4
  · exact hh
  · have D : (4096:Nat) ∣ 12628581909843253248 := by
      refine ⟨8^(h-4)*d,?_⟩
      conv => lhs; rw [e,show h=4+(h-4) by omega,Nat.pow_add]
      change (4096*8^(h-4))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(4096:Nat) ∣ 12628581909843253248) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 20445 h d := by
  rintro h d ⟨_,e,g⟩
  change 12628581909843253248=8^h*d at e
  have limit := depth3Only h d e
  have ed : d=12628581909843253248/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 4, (9^z.val*(12628581909843253248/8^z.val))%32≠26 ∧
      (9^z.val*(12628581909843253248/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(12628581909843253248/8^h))%32≠26 at h0
  change (9^h*(12628581909843253248/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 712083096224240 := by
  rintro ⟨n,h,j⟩
  have hn : n < 51 := by
    by_cases ng : n < 51
    · exact ng
    · have h' : (2:Nat)^51 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 2251799813685248 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 51, ¬Joined 712083096224240 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 712083096224240 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 712083096224240)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 712083096224240 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 63
  · have h : (2:Nat)^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) hk
    change 14015931582981717628 = 2^k at e
    omega
  · have h : (2:Nat)^64 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 14015931582981717628 = 2^k at e
    omega

theorem strictWitness : Pending (4480039468238572639315) ∧ ¬Added (4480039468238572639315) ∧
    (¬∃ t, 4480039468238572639315=a t ∧ Power t) ∧ ¬GapFiveTwoUnion.Extra (4480039468238572639315) := by
  change Pending 4480039468238572639315 ∧ _
  refine ⟨Salida545875.activeA 712083096224240,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=712083096224240 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=712083096224240 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev1 : GapFiveAdaptiveUnion.Extra 4480039468238572639315 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 4480039468238572639315 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=4 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 4480039468238572639315 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 4480039468238572639315 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 4480039468238572639315 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=83744373 := by omega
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





theorem strict : Extra 4480039468238572639315 ∧ Pending 4480039468238572639315 ∧ ¬Added 4480039468238572639315 ∧
    (¬∃ t, 4480039468238572639315=a t ∧ Power t) ∧ ¬GapFiveTwoUnion.Extra 4480039468238572639315 :=
  ⟨Or.inr (Or.inl ⟨0,by decide⟩),strictWitness⟩
#print axioms iff_remaining
#print axioms strict
end GapFiveLowUnion
