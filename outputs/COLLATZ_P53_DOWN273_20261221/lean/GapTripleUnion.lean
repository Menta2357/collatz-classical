import GapFiveLowUnion
import GapTripleCover
import GapFiveLowCover
import GapFiveTwoEarly
import GapFiveHeightGate

namespace GapTripleUnion

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Cut (i : Nat) : Prop :=
  (∃ t h d z : Nat, i=44868622104722261169235+64621732218373901647872*t ∧ 0<d ∧ 405187056501435200232+583567942034732582448*t=2^h*d ∧ 3^h*d=4*z+3) ∨
    (∃ t h d z : Nat, i=73589391979555106346067+193865196655121704943616*t ∧ 0<d ∧ 664550586294649681320+1750703826104197747344*t=2^h*d ∧ 3^h*d=4*z+3) ∨
    (∃ t h d z : Nat, i=23328044698597627286611+581595589965365114830848*t ∧ 0<d ∧ 210664409156524339416+5252111478312593242032*t=2^h*d ∧ 3^h*d=4*z+3) ∨
    (∃ t h d z : Nat, i=12557755995535310345299+64621732218373901647872*t ∧ 0<d ∧ 113403085484068909008+583567942034732582448*t=2^h*d ∧ 3^h*d=4*z+3) ∨
    (∃ t h d z : Nat, i=170521990307115958817875+193865196655121704943616*t ∧ 0<d ∧ 1539902499346748554992+1750703826104197747344*t=2^h*d ∧ 3^h*d=4*z+3) ∨
    (∃ t h d z : Nat, i=314125839681280184702035+581595589965365114830848*t ∧ 0<d ∧ 2836720148312820960432+5252111478312593242032*t=2^h*d ∧ 3^h*d=4*z+3)
def Extra (i : Nat) : Prop := GapFiveLowUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,h,d,z,rfl,hd,e,f⟩|⟨t,h,d,z,rfl,hd,e,f⟩|⟨t,h,d,z,rfl,hd,e,f⟩|⟨t,h,d,z,rfl,hd,e,f⟩|⟨t,h,d,z,rfl,hd,e,f⟩|⟨t,h,d,z,rfl,hd,e,f⟩
  · exact GapTripleCover.cover4_3 t h d z hd e f ih
  · exact GapTripleCover.cover4_26 t h d z hd e f ih
  · exact GapTripleCover.cover4_60 t h d z hd e f ih
  · exact GapTripleCover.cover36_3 t h d z hd e f ih
  · exact GapTripleCover.cover36_26 t h d z hd e f ih
  · exact GapTripleCover.cover36_60 t h d z hd e f ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) pay)

private theorem depth3Only (h d : Nat) (e : 126478142312900364288=8^h*d) : h<4 := by
  by_cases hh : h<4
  · exact hh
  · have D : (4096:Nat) ∣ 126478142312900364288 := by
      refine ⟨8^(h-4)*d,?_⟩
      conv => lhs; rw [e,show h=4+(h-4) by omega,Nat.pow_add]
      change (4096*8^(h-4))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(4096:Nat) ∣ 126478142312900364288) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 204765 h d := by
  rintro h d ⟨_,e,g⟩
  change 126478142312900364288=8^h*d at e
  have limit := depth3Only h d e
  have ed : d=126478142312900364288/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 4, (9^z.val*(126478142312900364288/8^z.val))%32≠26 ∧
      (9^z.val*(126478142312900364288/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(126478142312900364288/8^h))%32≠26 at h0
  change (9^h*(126478142312900364288/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 7131675418968560 := by
  rintro ⟨n,h,j⟩
  have hn : n < 54 := by
    by_cases ng : n < 54
    · exact ng
    · have h' : (2:Nat)^54 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 18014398509481984 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 54, ¬Joined 7131675418968560 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 7131675418968560 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 7131675418968560)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 7131675418968560 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 66
  · have h : (2:Nat)^k ≤ 2^66 := Nat.pow_le_pow_right (by decide) hk
    change 140372767271558168188 = 2^k at e
    omega
  · have h : (2:Nat)^67 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 140372767271558168188 = 2^k at e
    omega

theorem strictWitness : Pending (44868622104722261169235) ∧ ¬Added (44868622104722261169235) ∧
    (¬∃ t, 44868622104722261169235=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (44868622104722261169235) := by
  change Pending 44868622104722261169235 ∧ _
  refine ⟨Salida545875.activeA 7131675418968560,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=7131675418968560 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=7131675418968560 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 44868622104722261169235 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 44868622104722261169235 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 44868622104722261169235 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=44 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 44868622104722261169235 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 44868622104722261169235 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 44868622104722261169235 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=838719093 := by omega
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





theorem strict : Extra 44868622104722261169235 ∧ Pending 44868622104722261169235 ∧ ¬Added 44868622104722261169235 ∧
    (¬∃ t, 44868622104722261169235=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra 44868622104722261169235 :=
  ⟨Or.inr (Or.inl ⟨0,3,50648382062679400029,341876578923085950195,by decide,by decide,by decide,by decide⟩),strictWitness⟩
#print axioms iff_remaining
#print axioms strict
end GapTripleUnion
