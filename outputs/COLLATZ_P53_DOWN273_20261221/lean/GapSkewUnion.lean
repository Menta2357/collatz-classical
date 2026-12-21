import Entrada545875Skew
namespace GapSkewUnion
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
  CrossCRTUnion.Extra i ∨ ∃ t, i=ind t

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
    · rcases e with prev|⟨t,rfl⟩
      · rcases prev with p0|⟨pr,depth,t,mem,rfl⟩|⟨pr,depth,t,mem,rfl⟩
        · rcases p0 with ⟨t,rfl,g⟩|⟨t,rfl⟩|⟨t,rfl⟩
          · exact Entrada545875ExactFallback.finishWidened t g ind
          · exact CrossWidths.p4 t ind
          · exact CrossWidths.p7 t ind
        · exact CrossCRTWidths.pay3 pr depth t mem ind
        · exact CrossCRTWidths.pay60 pr depth t mem ind
      · exact Entrada545875Skew.close t ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

private theorem notShort : ¬Short 453582320 := by
  rintro ⟨n,h,j⟩
  have hn : n < 30 := by
    by_cases ng : n < 30
    · exact ng
    · have h' : (2:Nat)^30 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 1073741824 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 30, ¬Joined 453582320 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 453582320 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 453582320)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 453582320 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 43
  · have h : (2:Nat)^k ≤ 2^43 := Nat.pow_le_pow_right (by decide) hk
    change 8927860806268 = 2^k at e
    omega
  · have h : (2:Nat)^44 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 8927860806268 = 2^k at e
    omega

theorem strictWitness : Pending (ind 0) ∧ ¬Added (ind 0) ∧
    (¬∃ t, ind 0=a t ∧ Power t) ∧ ¬CrossCRTUnion.Extra (ind 0) := by
  change Pending 2853693209203795 ∧ _
  refine ⟨Salida545875.activeA 453582320,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · unfold ind at hs
      omega
    · unfold a ind at hs
      omega
    · have eq : t=453582320 := by unfold a ind at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=453582320 := by unfold a ind at ht; omega
    subst t
    exact notPower p
  · intro prior
    rcases prior with cs | ⟨p,h,t,mem,ht⟩ | ⟨p,h,t,mem,ht⟩
    · rcases cs with ⟨t,ht,g⟩|⟨t,ht⟩|⟨t,ht⟩
      · have eq : t=53 := by unfold ind at ht; omega
        subst t
        revert g
        decide +kernel
      · unfold ind CrossWidths.ind at ht
        omega
      · unfold ind CrossWidths.ind at ht
        omega
    · unfold ind CrossCRTWidths.ind3 at ht
      omega
    · unfold ind CrossCRTWidths.ind60 at ht
      omega

theorem strict : Extra (ind 0) ∧ Pending (ind 0) ∧ ¬Added (ind 0) ∧
    (¬∃ t, ind 0=a t ∧ Power t) ∧ ¬CrossCRTUnion.Extra (ind 0) :=
  ⟨Or.inr ⟨0,rfl⟩,strictWitness⟩
#print axioms iff_remaining
#print axioms strict
end GapSkewUnion
