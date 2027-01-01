import Candidate1107Fold
import GapFiveCover
import GapSmallTemplates
namespace GapFiveUnion

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Cut (i : Nat) : Prop :=
  (∃ t : Nat, i=74370834942451536979+126214320739011526656*t) ∨
  (∃ t : Nat, i=144489902019680162899+378642962217034579968*t) ∨
  ∃ t : Nat, i=999942520361869399123+1135928886651103739904*t
def Extra (i : Nat) : Prop := GapSkewFastUnion.Extra i ∨ Cut i

theorem pay : Candidate1107Fold.CanPay Cut := by
  intro i e ih
  rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact GapFiveCover.cover3 t ih
  · exact GapFiveCover.cover26 t ih
  · exact GapFiveCover.cover60 t ih

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Candidate1107Fold.Rest Extra :=
  Candidate1107Fold.iff_remaining Extra
    (Candidate1107Fold.union _ _ Candidate1107Fold.existing pay)
private theorem notShort : ¬Short 11820925862384 := by
  rintro ⟨n,h,j⟩
  have hn : n < 45 := by
    by_cases ng : n < 45
    · exact ng
    · have h' : (2:Nat)^45 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 35184372088832 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 45, ¬Joined 11820925862384 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 11820925862384 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 11820925862384)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 11820925862384 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 57
  · have h : (2:Nat)^k ≤ 2^57 := Nat.pow_le_pow_right (by decide) hk
    change 232671283749305980 = 2^k at e
    omega
  · have h : (2:Nat)^58 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 232671283749305980 = 2^k at e
    omega

theorem strictWitness : Pending (74370834942451536979) ∧ ¬Added (74370834942451536979) ∧
    (¬∃ t, 74370834942451536979=a t ∧ Power t) ∧ ¬GapSkewFastUnion.Extra (74370834942451536979) := by
  change Pending 74370834942451536979 ∧ _
  refine ⟨Salida545875.activeA 11820925862384,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=11820925862384 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=11820925862384 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have skew : GapSkewUnion.Extra 74370834942451536979 := by
      rcases prior with h | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ | ⟨t,h⟩ <;> first | exact h | omega
    have alt : CrossCRTUnion.Extra 74370834942451536979 := by
      rcases skew with h | ⟨t,ht⟩
      · exact h
      · unfold Entrada545875Skew.ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=1390197 := by omega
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



theorem strict : Extra 74370834942451536979 ∧ Pending 74370834942451536979 ∧ ¬Added 74370834942451536979 ∧
    (¬∃ t, 74370834942451536979=a t ∧ Power t) ∧ ¬GapSkewFastUnion.Extra 74370834942451536979 :=
  ⟨Or.inr (Or.inl ⟨0,by decide⟩),strictWitness⟩
#print axioms iff_remaining
#print axioms strict
end GapFiveUnion
