import NexoR370InvariantColor
import NexoTernaryHeightX
namespace NexoR370ComponentExtractor
open Pruned370 Selector370Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def Join (N x : Nat) : Prop := ∃ t s, orbit N t=orbit x s
def Outside (N x : Nat) : Prop := ¬Join N x
theorem join_step (N x : Nat) : Join N (step x) ↔ Join N x := by
  constructor
  · rintro ⟨t,s,H⟩
    exact ⟨t,s+1,H⟩
  · rintro ⟨t,s,H⟩
    cases s with
    | zero =>
      have E : orbit N t=x := H
      refine ⟨t+1,0,?_⟩
      rw [NexoTernaryHeightX.orbit_add,E]
      rfl
    | succ s => exact ⟨t,s,H⟩
theorem outside_step (N x : Nat) : Outside N (step x) ↔ Outside N x :=
  not_congr (join_step N x)
theorem outside_one (N : Nat) (bad : ¬Conv N) : Outside N 1 := by
  rintro ⟨t,s,H⟩
  apply bad
  apply (conv_shift N t).mp
  rw [H]
  exact (conv_shift 1 s).mpr ⟨0,rfl⟩
theorem extractor (N : Nat) (pos : 0<N) (bad : ¬Conv N) :
    ∃ s, Rem root s ∧ Outside N (81*s+2) ∧ Join N (729*s+20) := by
  classical
  by_cases yes : ∃ s, Rem root s ∧ Outside N (81*s+2) ∧ Join N (729*s+20)
  · exact yes
  · exfalso
    have test : ∀ s, Rem root s → NexoR370InvariantColor.CTransfer (Outside N) (27*s) := by
      intro s mem HX
      change ¬Join N (27*(27*s)+20)
      intro HY
      apply yes
      refine ⟨s,mem,?_,?_⟩
      · simpa [NexoR370InvariantColor.CTransfer,←Nat.mul_assoc] using HX
      · simpa [←Nat.mul_assoc] using HY
    have H := NexoR370InvariantColor.reduced_color (Outside N) (outside_step N) (outside_one N bad) test N pos
    exact H ⟨0,0,rfl⟩
#print axioms extractor
end NexoR370ComponentExtractor
