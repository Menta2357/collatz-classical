import Entrada545875Cross
import Union1107Wide68
namespace CrossWidths
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Salida545875 (Pending Restricted a b)
open Entrance1107 (Added Joined Short Terminal Power)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def ind (p t : Nat) := 23668038831773865043+47330370277129322496*(p+32*t)

theorem p4 (t : Nat) (ih : Restricted (ind 4 t)) : Transfer (ind 4 t) := by
  exact Entrada545875Cross.close 4 32 t (by decide +kernel)
    (by intro u; omega) (by intro u; omega) (by intro u; omega) ih

theorem p7 (t : Nat) (ih : Restricted (ind 7 t)) : Transfer (ind 7 t) := by
  exact Entrada545875Cross.close 7 32 t (by decide +kernel)
    (by intro u; omega) (by intro u; omega) (by intro u; omega) ih

private theorem notShort : ¬Short 33853772471792 := by
  rintro ⟨n,h,j⟩
  have hn : n < 46 := by
    by_cases ng : n < 46
    · exact ng
    · have h' : (2:Nat)^46 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      change 70368744177664 ≤ 2^n at h'
      omega
  have q : ∀ z : Fin 46, ¬Joined 33853772471792 z.val := by unfold Joined; decide +kernel
  exact q ⟨n,hn⟩ j

private theorem notTerminal : ¬Terminal 33853772471792 := by
  rintro ⟨n,hn,e⟩
  have q : ∀ z : Fin 110, orbit (X (b 33853772471792)) z.val ≠ 1 := by decide +kernel
  exact q ⟨n,by omega⟩ e

private theorem notPower : ¬Power 33853772471792 := by
  rintro ⟨k,e⟩
  by_cases hk : k ≤ 59
  · have h : (2:Nat)^k ≤ 2^59 := Nat.pow_le_pow_right (by decide) hk
    change 666343803562283644 = 2^k at e
    omega
  · have h : (2:Nat)^60 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    change 666343803562283644 = 2^k at e
    omega

theorem strictWitness : Pending (ind 4 0) ∧ ¬Added (ind 4 0) ∧
    (¬∃ t, ind 4 0=a t ∧ Power t) ∧ ¬Union1107Wide68.Extra (ind 4 0) := by
  change Pending 212989519940291155027 ∧ _
  refine ⟨Salida545875.activeA 33853772471792,?_,?_,?_⟩
  · intro h
    rcases h with ⟨s,hs⟩ | ⟨s,hs,_⟩ | ⟨t,ht,c⟩
    · unfold ind at hs
      omega
    · unfold a ind at hs
      omega
    · have eq : t=33853772471792 := by unfold a ind at ht; omega
      subst t
      rcases c with sh | zero | te
      · exact notShort sh
      · omega
      · exact notTerminal te
  · rintro ⟨t,ht,p⟩
    have eq : t=33853772471792 := by unfold a ind at ht; omega
    subst t
    exact notPower p
  · rintro ⟨t,ht,good⟩
    have eq : t=3981365 := by unfold ind at ht; omega
    subst t
    revert good
    decide +kernel
#print axioms p4
#print axioms p7
#print axioms strictWitness
end CrossWidths
