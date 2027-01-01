import NexoClose91
import NexoMersenneReserveComplete

namespace K2Reserve92
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open K2Origin112 (Root)
open NexoRest51 (Corridor Outside)
open NexoMersenneActualProgression (I)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 4096

abbrev Prior := K2Golden149.Updated
def Updated (i : Nat) := Prior i ∨ Corridor i
abbrev Remaining := Outside

theorem sameM0 : K2Period.m0 = NexoMersenneModularGuardV3.m0 := rfl
theorem sameL : K2Period.L = NexoMersenneModularGuardV3.L := by decide +kernel

theorem book (z : Nat) : Root (I z) z := by
  unfold Root
  rw [sameM0, sameL]
  exact NexoMersenneActualProgression.iBook z

theorem root_iff (i z : Nat) : Root i z ↔ i = I z := by
  constructor
  · intro h
    have e : 9*i+7 = 9*I z+7 := Eq.trans h (Eq.symm (book z))
    omega
  · rintro rfl
    exact book z

theorem exists_root (z : Nat) : ∃ i, Root i z := ⟨I z, book z⟩

theorem injective : Function.Injective I := by
  intro u v e
  have E := NexoMersenneActualProgression.iBook u
  rw [e,NexoMersenneActualProgression.iBook v] at E
  have h := Nat.pow_right_injective (by decide : 2 ≤ (2:Nat)) E
  unfold NexoMersenneModularGuardV3.m at h
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < NexoMersenneModularGuardV3.L)
    (Nat.add_left_cancel h)).symm

theorem disjoint (i : Nat) (c : Corridor i) : ¬K2Golden149.Added i := by
  have ph := NexoRest51.phase i c
  rintro ⟨r,_,n,eq⟩
  rw [eq] at ph
  have g : GG149.I (r+27*n)%2048=149 := by
    unfold GG149.I GG149.family Prog.at
    rw [Nat.add_mod,Nat.mul_mod]
    simp only [Nat.reducePow,Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
  exact absurd (ph.symm.trans g) (by decide)

theorem fresh (i z : Nat) (h : Root i z) : LiveNow i ∧ ¬K2Golden149.Updated i := by
  have off := disjoint i ⟨z,h⟩
  obtain ⟨li,old⟩ := NexoMersenneReserveComplete.fresh z
  rw [← (root_iff i z).mp h] at li old
  exact ⟨li, fun u => u.elim old off⟩

theorem everyFresh (i : Nat) (c : Corridor i) : LiveNow i ∧ ¬Prior i := by
  obtain ⟨z,h⟩ := c
  exact fresh i z h

theorem preserve_all_cuts (i : Nat) : Prior i → Updated i := Or.inl
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Corridor i := by
  constructor
  · rintro ⟨_,off,h⟩
    exact h.resolve_left off
  · intro c
    exact ⟨(everyFresh i c).1,(everyFresh i c).2,.inr c⟩

theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ ((LiveNow i ∧ ¬Prior i) ∧ ¬Corridor i) := by
  unfold Updated
  simp only [not_or, and_assoc]

theorem outside_eq : Outside = Rest Updated := rfl
theorem restore : Remaining → K2Golden149.Remaining := NexoClose91.restore
theorem remaining_iff : K2Golden149.Remaining ↔ Remaining := NexoClose91.remaining_iff
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Golden149.convergence_iff_remaining.trans remaining_iff
theorem witness : LiveNow (I 0) ∧ ¬Prior (I 0) ∧ Updated (I 0) :=
  (exact_delta _).mpr ⟨0,book 0⟩
end K2Reserve92
