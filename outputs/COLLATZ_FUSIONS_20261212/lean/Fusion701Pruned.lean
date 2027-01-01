import Fusion701
import Base65Nexo

namespace Fusion701Pruned
open Nexo701 TernaryBridge

def NeighborGuard (u : Nat) : Prop :=
  (∃ a k c, u=4*a ∧ 9*a+1=2*4^k*c ∧ (3^k*c)%8=1) ∨
  (∃ a k c, u=4*a+1 ∧ 81*a+25=32*4^k*c ∧ (3^k*c)%8=1)

def Odd65Guard (u : Nat) : Prop := ∃ t, u=Base65Odd.seed t

def Even65Guard (u : Nat) : Prop :=
  ∃ j a k c, u=Base65Nexo.seed j ∧ Base65Nexo.pivot j=64*a+2 ∧
    9*a=4^k*c ∧ (3^k*c)%8=1

theorem structural_pruned {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base0 : ∀ u, ¬3 ∣ (u+1) → ¬8192 ∣ (u+1) → ¬NeighborGuard u → P C u)
    (base65 : ∀ u, u%81=65 → ¬4096 ∣ (u+1) → ¬(Odd65Guard u ∨ Even65Guard u) → P C u) :
    ∀ u, P C u := by
  classical
  have full0 : Fusion701.Base0 C := by
    intro u ternary dyadic
    by_cases h : NeighborGuard u
    · rcases h with ⟨a,k,c,rfl,reserve,phase⟩ | ⟨a,k,c,rfl,reserve,phase⟩
      · exact (Base0Neighbors.base0_even_transfer stable a k c reserve phase).mp
      · exact (Base0Neighbors.base0_odd_transfer stable a k c reserve phase).mp
    · exact base0 u ternary dyadic h
  have full65 : Fusion701.Base65 C := by
    intro u ternary dyadic
    by_cases h : Odd65Guard u ∨ Even65Guard u
    · rcases h with ⟨t,rfl⟩ | ⟨j,a,k,c,rfl,entry,reserve,phase⟩
      · exact Base65Odd.base65_odd stable full0 t
      · exact Base65Nexo.even_arm stable full0 j a k c entry reserve phase
    · exact base65 u ternary dyadic h
  exact Fusion701.structural stable full0 full65

end Fusion701Pruned
