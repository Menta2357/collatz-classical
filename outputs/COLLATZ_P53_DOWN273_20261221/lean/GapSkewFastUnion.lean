import GapSkewUnion
import GapSkewFastCover
import GapSkewFast103
namespace GapSkewFastUnion
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open Salida545875 (Pending Restricted a b)
open Entrance1107 (Added Power)
open CrossCRTWidths (rows3 rows60 ind3 ind60)
open TerrasClock (orbit)
open Entrada545875Skew (ind)
open Entrance1107 (Joined Short Terminal)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Extra (i : Nat) : Prop :=
  GapSkewUnion.Extra i ∨ (∃ t : Nat, i=58594044850075096147+63107160369505763328*t) ∨
    (∃ t : Nat, i=2498791188292195411+189321481108517289984*t) ∨
    (∃ t : Nat, i=289986966204929561683+567964443325551869952*t) ∨
    (∃ t : Nat, i=23774176091509904467+63107160369505763328*t) ∨
    (∃ t : Nat, i=30786082799232767059+189321481108517289984*t) ∨
    (∃ t : Nat, i=318274257815870133331+567964443325551869952*t)

def Rest : Prop := ∀ i, Pending i → ¬Added i →
  (¬∃ t, i=a t ∧ Power t) → ¬Extra i → Transfer i

theorem iff_remaining :
  CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Rest := by
  refine ⟨fun h i hp _ _ _ => Salida545875.scope.mp h i hp, ?_⟩
  intro ext
  apply Salida545875.scope.mpr
  have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Pending i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih i hR hp
    have ind : Restricted i := by
      intro j jp jd
      have low : newRank j<n := by unfold NewDown at jd; omega
      exact ih _ low _ rfl jp
    by_cases h : Added i
    · exact Entrance1107.pay h ind
    by_cases p : ∃ t, i=a t ∧ Power t
    · obtain ⟨t,rfl,ht⟩ := p
      exact Salida545875.viaExit _ ind (fun _ => Entrance1107.powerEntry ht)
    by_cases e : Extra i
    · rcases e with prev|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
      · rcases prev with p1|⟨t,rfl⟩
        · rcases p1 with p0|⟨pr,depth,t,mem,rfl⟩|⟨pr,depth,t,mem,rfl⟩
          · rcases p0 with ⟨t,rfl,g⟩|⟨t,rfl⟩|⟨t,rfl⟩
            · exact Entrada545875ExactFallback.finishWidened t g ind
            · exact CrossWidths.p4 t ind
            · exact CrossWidths.p7 t ind
          · exact CrossCRTWidths.pay3 pr depth t mem ind
          · exact CrossCRTWidths.pay60 pr depth t mem ind
        · exact Entrada545875Skew.close t ind
      · exact GapSkewFast103.cover729_3 t ind
      · exact GapSkewFast103.cover729_26 t ind
      · exact GapSkewFast103.cover729_60 t ind
      · exact GapSkewFastCover.cover799_3 t ind
      · exact GapSkewFastCover.cover799_26 t ind
      · exact GapSkewFastCover.cover799_60 t ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

private theorem notShort : ¬Short 397172163056 := by
  rintro ⟨n,h,j⟩
  have hn : n < 40 := by
    by_cases ng : n < 40
    · exact ng
    · have h' : (2:Nat)^40 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 1099511627776 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 40, ¬Joined 397172163056 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 397172163056 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 397172163056)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 397172163056 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 52
  · have h : (2:Nat)^k ≤ 2^52 := Nat.pow_le_pow_right (by decide) hk
    change 7817539685432956 = 2^k at e
    omega
  · have h : (2:Nat)^53 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 7817539685432956 = 2^k at e
    omega

theorem strictWitness : Pending (2498791188292195411) ∧ ¬Added (2498791188292195411) ∧
    (¬∃ t, 2498791188292195411=a t ∧ Power t) ∧ ¬GapSkewUnion.Extra (2498791188292195411) := by
  change Pending 2498791188292195411 ∧ _
  refine ⟨Salida545875.activeA 397172163056,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=397172163056 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=397172163056 := by unfold a at ht; omega
    subst t
    exact notPower p
  · intro prior
    have alt : CrossCRTUnion.Extra 2498791188292195411 := by
      rcases prior with h | ⟨t,ht⟩
      · exact h
      · unfold ind at ht
        omega
    rcases alt with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=46709 := by omega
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


theorem strict : Extra 2498791188292195411 ∧ Pending 2498791188292195411 ∧ ¬Added 2498791188292195411 ∧
    (¬∃ t, 2498791188292195411=a t ∧ Power t) ∧ ¬GapSkewUnion.Extra 2498791188292195411 :=
  ⟨Or.inr (Or.inr (Or.inl ⟨0,by decide⟩)),strictWitness⟩
#print axioms iff_remaining
#print axioms strict
end GapSkewFastUnion
