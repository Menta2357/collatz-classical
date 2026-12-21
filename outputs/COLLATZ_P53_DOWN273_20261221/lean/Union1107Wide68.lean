import Entrada545875ExactWidened
import Entrada545875ExactCandidate
import Powers701

namespace Union1107Wide68
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open Salida545875 (Pending Restricted a b)
open TerrasClock (orbit)
open Entrance1107 (Added Power Short Terminal Joined)

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def Extra (i : Nat) : Prop :=
  ∃ t : Nat, i=18373266658387+53496602689536*t ∧ Entrada545875ExactFallback.widened t=true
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
      exact Entrada545875ExactFallback.finishWidened t g ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

private theorem notShort : ¬Short 2920352 := by
  rintro ⟨n,h,j⟩
  have hn : n < 23 := by
    by_cases ng : n < 23
    · exact ng
    · have h' : (2:Nat)^23 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 8388608 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 23, ¬Joined 2920352 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 2920352 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 2920352)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 2920352 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 35
  · have h : (2:Nat)^k ≤ 2^35 := Nat.pow_le_pow_right (by decide) hk
    change 57481290124 = 2^k at e
    omega
  · have h : (2:Nat)^36 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 57481290124 = 2^k at e
    omega

theorem previous {i : Nat} (e : Entrada545875ExactCandidate.Extra i) : Extra i := by
  obtain ⟨t, rfl, g⟩ := e
  exact ⟨t,rfl,decide_eq_true (Or.inl g)⟩

theorem strictWitness : Extra 18373266658387 ∧ Pending 18373266658387 ∧
    ¬Added 18373266658387 ∧ (¬∃ t, 18373266658387=a t ∧ Power t) ∧
    ¬Entrada545875ExactCandidate.Extra 18373266658387 := by
  have ex : Extra 18373266658387 := ⟨0,by decide,by decide⟩
  refine ⟨ex,pending ex,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · omega
    · unfold a at hs
      omega
    · have eq : t=2920352 := by unfold a at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=2920352 := by unfold a at ht; omega
    subst t
    exact notPower p
  · rintro ⟨t,he,g⟩
    have ht : t=0 := by omega
    subst t
    exact g (Or.inl rfl)
#print axioms iff_remaining
#print axioms strictWitness
end Union1107Wide68
