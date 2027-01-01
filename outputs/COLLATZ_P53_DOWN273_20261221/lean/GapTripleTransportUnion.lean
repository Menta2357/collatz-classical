import GapTripleBypassUnion
import GapTripleBypassTransport
namespace GapTripleTransportUnion
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384


def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=109490354323096162817107+258486928873495606591488*t) ∨
  (∃ t : Nat, i=238733818759843966112851+258486928873495606591488*t) ∨
  (∃ t : Nat, i=267454588634676811289683+775460786620486819774464*t) ∨
  (∃ t : Nat, i=655184981944920221176915+775460786620486819774464*t) ∨
  (∃ t : Nat, i=23328044698597627286611+2326382359861460459323392*t) ∨
  (∃ t : Nat, i=1186519224629327856948307+2326382359861460459323392*t) ∨
  (∃ t : Nat, i=61024055159315736581203+258486928873495606591488*t) ∨
  (∃ t : Nat, i=190267519596063539876947+258486928873495606591488*t) ∨
  (∃ t : Nat, i=125645787377689638229075+258486928873495606591488*t) ∨
  (∃ t : Nat, i=254889251814437441524819+258486928873495606591488*t) ∨
  (∃ t : Nat, i=25123092815774680110163+775460786620486819774464*t) ∨
  (∃ t : Nat, i=412853486126018089997395+775460786620486819774464*t) ∨
  (∃ t : Nat, i=218988289470896385053779+775460786620486819774464*t) ∨
  (∃ t : Nat, i=606718682781139794941011+775460786620486819774464*t) ∨
  (∃ t : Nat, i=168726942189938905994323+2326382359861460459323392*t) ∨
  (∃ t : Nat, i=1331918122120669135656019+2326382359861460459323392*t) ∨
  (∃ t : Nat, i=750322532155304020825171+2326382359861460459323392*t) ∨
  (∃ t : Nat, i=1913513712086034250486867+2326382359861460459323392*t)
def Extra (i : Nat) : Prop := GapTripleBypassUnion.Extra i ∨ Cut i
theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapTripleBypassTransport.cover4_3_0 t ih
  · exact GapTripleBypassTransport.cover4_3_1 t ih
  · exact GapTripleBypassTransport.cover4_26_0 t ih
  · exact GapTripleBypassTransport.cover4_26_1 t ih
  · exact GapTripleBypassTransport.cover4_60_0 t ih
  · exact GapTripleBypassTransport.cover4_60_1 t ih
  · exact GapTripleBypassTransport.cover52_3_0 t ih
  · exact GapTripleBypassTransport.cover52_3_1 t ih
  · exact GapTripleBypassTransport.cover52_3_2 t ih
  · exact GapTripleBypassTransport.cover52_3_3 t ih
  · exact GapTripleBypassTransport.cover52_26_0 t ih
  · exact GapTripleBypassTransport.cover52_26_1 t ih
  · exact GapTripleBypassTransport.cover52_26_2 t ih
  · exact GapTripleBypassTransport.cover52_26_3 t ih
  · exact GapTripleBypassTransport.cover52_60_0 t ih
  · exact GapTripleBypassTransport.cover52_60_1 t ih
  · exact GapTripleBypassTransport.cover52_60_2 t ih
  · exact GapTripleBypassTransport.cover52_60_3 t ih
theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
     (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _
      (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) GapTripleUnion.pay) GapTripleBypassUnion.pay) pay)
private theorem depth3Only (h d : Nat) (e : 172017966474123208704=8^h*d) : h<4 := by
  by_cases hh : h<4
  · exact hh
  · have D : (4096:Nat) ∣ 172017966474123208704 := by
      refine ⟨8^(h-4)*d,?_⟩
      conv => lhs; rw [e,show h=4+(h-4) by omega,Nat.pow_add]
      change (4096*8^(h-4))*d=_
      ac_rfl
    exact False.elim ((by decide : ¬(4096:Nat) ∣ 172017966474123208704) D)

private theorem noAdaptive : ∀ h d, ¬GapFiveAdaptiveCover.Good 278493 h d := by
  rintro h d ⟨_,e,g⟩
  change 172017966474123208704=8^h*d at e
  have limit := depth3Only h d e
  have ed : d=172017966474123208704/8^h := by
    conv => rhs; rw [e]
    exact (Nat.mul_div_cancel_left d (Nat.pow_pos (by decide : 0<8))).symm
  have fh : ∀ z : Fin 4, (9^z.val*(172017966474123208704/8^z.val))%32≠26 ∧
      (9^z.val*(172017966474123208704/8^z.val))%64≠18 := by decide +kernel
  obtain ⟨h0,h1⟩ := fh ⟨h,limit⟩
  change (9^h*(172017966474123208704/8^h))%32≠26 at h0
  change (9^h*(172017966474123208704/8^h))%64≠18 at h1
  rcases g with ⟨v,hg⟩|⟨v,hg⟩
  · apply h0
    rw [←ed,hg,Nat.add_mul_mod_self_left]
  · apply h1
    rw [←ed,hg,Nat.add_mul_mod_self_left]
private theorem notShort : ¬Short 9699512348066288 := by
  rintro ⟨n,h,j⟩
  have hn : n < 55 := by
    by_cases ng : n < 55
    · exact ng
    · have h' : (2:Nat)^55 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 36028797018963968 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 55, ¬Joined 9699512348066288 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 9699512348066288 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 9699512348066288)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 9699512348066288 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 67
  · have h : (2:Nat)^k ≤ 2^67 := Nat.pow_le_pow_right (by decide) hk
    change 190915501546988748412 = 2^k at e
    omega
  · have h : (2:Nat)^68 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 190915501546988748412 = 2^k at e
    omega

theorem strictWitness : Pending (61024055159315736581203) ∧ ¬Added (61024055159315736581203) ∧
    (¬∃ t, 61024055159315736581203=a t ∧ Power t) ∧ ¬GapFiveLowUnion.Extra (61024055159315736581203) := by
  change Pending 61024055159315736581203 ∧ _
  refine ⟨Salida545875.activeA 9699512348066288,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=9699512348066288 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=9699512348066288 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have prev0 : GapFiveTwoUnion.Extra 61024055159315736581203 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩  <;> first | exact h | omega
    have prev1 : GapFiveAdaptiveUnion.Extra 61024055159315736581203 := by
      rcases prev0 with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have prev : GapFiveUnion.Extra 61024055159315736581203 := by
      rcases prev1 with good | ⟨t,h,d,ht,ok⟩ | ⟨t,h,d,ht,_⟩ | ⟨t,h,d,ht,_⟩
      · exact good
      · have ht0 : t=60 := by omega
        subst t
        exact False.elim (noAdaptive h d ok)
      · omega
      · omega
    have fprior : GapSkewFastUnion.Extra 61024055159315736581203 := by
      rcases prev with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 61024055159315736581203 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 61024055159315736581203 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=1140708981 := by omega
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







theorem strict : Extra 61024055159315736581203 ∧ Pending 61024055159315736581203 ∧
    ¬Added 61024055159315736581203 ∧ (¬∃ t, 61024055159315736581203=a t ∧ Power t) ∧ ¬GapTripleBypassUnion.Extra 61024055159315736581203 := by
  obtain ⟨p,ad,pw,old⟩ := strictWitness
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide⟩))))))),p,ad,pw,?_⟩
  rintro ((ex|ex)|ex)
  · exact old ex
  · rcases ex with ⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩|⟨t,h,d,z,x,_,e,g⟩ <;> omega
  · rcases ex with ⟨t,x⟩|⟨t,x⟩|⟨t,x⟩ <;> omega
#print axioms iff_remaining
#print axioms strict
end GapTripleTransportUnion
