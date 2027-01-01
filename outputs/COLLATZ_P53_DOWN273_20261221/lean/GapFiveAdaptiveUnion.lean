import GapFiveUnion
import GapFiveForEveryHeight
namespace GapFiveAdaptiveUnion
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
open GapFiveAdaptiveCover (Good)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Cut (i : Nat) : Prop :=
  (∃ t h d : Nat, i=441181204590203786323+1009714565912092213248*t ∧ Good (2013+4608*t) h d) ∨
  (∃ t h d : Nat, i=889943233884466992211+3029143697736276639744*t ∧ Good (4061+13824*t) h d) ∨
  ∃ t h d : Nat, i=5153182512179967448147+9087431093208829919232*t ∧ Good (23517+41472*t) h d
def Extra (i : Nat) : Prop := GapFiveUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,h,d,rfl,g⟩|⟨t,h,d,rfl,g⟩|⟨t,h,d,rfl,g⟩
  · exact GapFiveAdaptiveCover.cover3 t h d g ih
  · exact GapFiveAdaptiveCover.cover26 t h d g ih
  · exact GapFiveAdaptiveCover.cover60 t h d g ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) pay)
private theorem notShort : ¬Short 2316981176910320 := by
  rintro ⟨n,h,j⟩
  have hn : n < 53 := by
    by_cases ng : n < 53
    · exact ng
    · have h' : (2:Nat)^53 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 9007199254740992 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 53, ¬Joined 2316981176910320 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 2316981176910320 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 2316981176910320)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 2316981176910320 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 65
  · have h : (2:Nat)^k ≤ 2^65 := Nat.pow_le_pow_right (by decide) hk
    change 45605140505125830268 = 2^k at e
    omega
  · have h : (2:Nat)^66 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 45605140505125830268 = 2^k at e
    omega

theorem strictWitness : Pending (14577185127359494771795) ∧ ¬Added (14577185127359494771795) ∧
    (¬∃ t, 14577185127359494771795=a t ∧ Power t) ∧ ¬GapFiveUnion.Extra (14577185127359494771795) := by
  change Pending 14577185127359494771795 ∧ _
  refine ⟨Salida545875.activeA 2316981176910320,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=2316981176910320 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=2316981176910320 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have fprior : GapSkewFastUnion.Extra 14577185127359494771795 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have skew : GapSkewUnion.Extra 14577185127359494771795 := by
      rcases fprior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 14577185127359494771795 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=272488053 := by omega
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




theorem strict : Extra 14577185127359494771795 ∧ Pending 14577185127359494771795 ∧ ¬Added 14577185127359494771795 ∧
    (¬∃ t, 14577185127359494771795=a t ∧ Power t) ∧ ¬GapFiveUnion.Extra 14577185127359494771795 := by
  refine ⟨Or.inr (Or.inl ⟨14,3,80255804708217834,by decide,?_⟩),strictWitness⟩
  exact ⟨by decide,by decide,Or.inl ⟨1828327551009087530,by decide⟩⟩
#print axioms iff_remaining
#print axioms strict
end GapFiveAdaptiveUnion
