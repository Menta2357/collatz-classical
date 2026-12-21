import Entrada545875Exact
import Powers701

namespace Entrada545875ExactCandidate
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open Salida545875 (Pending Restricted a b)
open TerrasClock (orbit)
open Entrance1107 (Added Power Short Terminal Joined)

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Extra (i : Nat) : Prop :=
  ∃ t : Nat, i=18373266658387+53496602689536*t ∧ ¬(t%27%3=0 ∨ t%27=26)
def Rest : Prop := ∀ i, Pending i → ¬Added i →
    (¬∃ t, i=a t ∧ Power t) → ¬Extra i → Transfer i

theorem pending {i : Nat} (e : Extra i) : Pending i := by
  obtain ⟨t,rfl,_⟩ := e
  have p := Salida545875.activeA (2920352+8503056*t)
  unfold a at p
  have eq : 545875+6291456*(2920352+8503056*t)=18373266658387+53496602689536*t := by omega
  rwa [eq] at p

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
    · obtain ⟨t,rfl,g⟩ := e
      exact Entrada545875Exact.finishExact t g ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

private theorem notShort : ¬Short 11423408 := by
  rintro ⟨n,h,j⟩
  have hn : n < 25 := by
    by_cases ng : n < 25
    · exact ng
    · have h' : (2:Nat)^25 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 33554432 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 25, ¬Joined 11423408 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 11423408 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 11423408)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 11423408 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 37
  · have h : (2:Nat)^k ≤ 2^37 := Nat.pow_le_pow_right (by decide) hk
    change 224846941372 = 2^k at e
    omega
  · have h : (2:Nat)^38 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 224846941372 = 2^k at e
    omega

theorem strictWitness : Extra 71869869347923 ∧ Pending 71869869347923 ∧
    ¬Added 71869869347923 ∧ ¬∃ t, 71869869347923=a t ∧ Power t := by
  have ex : Extra 71869869347923 := ⟨1,by decide,by decide⟩
  refine ⟨ex,pending ex,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=11423408 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=11423408 := by unfold a at ht; omega
    subst t
    exact notPower p
#print axioms iff_remaining
#print axioms strictWitness
end Entrada545875ExactCandidate
