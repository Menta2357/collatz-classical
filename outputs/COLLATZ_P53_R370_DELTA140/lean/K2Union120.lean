import K2Reserve92
import K2Fresh108
import NexoUnion120

namespace K2Union120
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open NexoUnion120 (New Both)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
abbrev Prior := K2Reserve92.Updated
abbrev Added := New
def Updated (i : Nat) := Prior i ∨ Added i
def Remaining := Rest Updated

def base : Nat := 2^5336*NexoAffine107.c/9
def stride : Nat := 2^5338*3^1101
def I (t : Nat) := base + stride*t
theorem agree (t : Nat) : NexoAffine107.u t = K2Fresh108.u t := rfl
theorem book (t : Nat) : 9*I t+7=2^5336*NexoAffine107.u t := by
  have B : 9*base+7=2^5336*NexoAffine107.c := by decide +kernel
  have S : 9*stride=2^5336*(4*K2Period.M) := by decide +kernel
  unfold I NexoAffine107.u
  rw [Nat.mul_add 9, Nat.add_right_comm, B, ←Nat.mul_assoc 9, S,
      Nat.mul_add ((2:Nat)^5336), Nat.mul_assoc ((2:Nat)^5336) (4*K2Period.M)]
theorem root_iff (i t : Nat) : 9*i+7=2^5336*NexoAffine107.u t ↔ i=I t := by
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
      (Nat.add_right_cancel (h.trans (book t).symm))
  · rintro rfl
    exact book t

theorem exists_root (t : Nat) : ∃! i : Nat, 9*i+7=2^5336*NexoAffine107.u t :=
  ⟨I t,book t,fun i h => (root_iff i t).mp h⟩
theorem injective : Function.Injective I := by
  intro t s h
  unfold I at h
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<stride) (Nat.add_left_cancel h)
theorem image (i : Nat) : Added i ↔ ∃ t, i=base+stride*t :=
  exists_congr (fun t => root_iff i t)
theorem everyFresh (i : Nat) (h : Added i) : LiveNow i ∧ ¬Prior i := by
  obtain ⟨t,e⟩ := h
  exact K2Fresh108.fresh i t e
theorem preserve_all_cuts (i : Nat) : Prior i → Updated i := Or.inl
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,off,h⟩
    exact h.resolve_left off
  · intro h
    exact ⟨(everyFresh i h).1,(everyFresh i h).2,.inr h⟩
theorem affine_delta (i : Nat) :
    (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ ∃ t, i=base+stride*t :=
  (exact_delta i).trans (image i)
theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ ((LiveNow i ∧ ¬Prior i) ∧ ¬Added i) := by
  unfold Updated
  simp only [not_or,and_assoc]
theorem union_iff (i : Nat) : Updated i ↔ K2Golden149.Updated i ∨ Both i :=
  or_assoc
theorem rest_iff : Remaining ↔ NexoUnion120.Remaining := by
  constructor
  · intro h i li off
    exact h i li (fun p => off ((union_iff i).mp p))
  · intro h i li off
    exact h i li (fun p => off ((union_iff i).mpr p))
theorem remaining_iff : K2Reserve92.Remaining ↔ Remaining :=
  NexoUnion120.remaining_iff.trans rest_iff.symm
theorem restore : Remaining → K2Reserve92.Remaining := remaining_iff.mpr
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Reserve92.convergence_iff_remaining.trans remaining_iff
theorem witness : LiveNow (I 0) ∧ ¬Prior (I 0) ∧ Updated (I 0) :=
  (exact_delta _).mpr ⟨0,book 0⟩
end K2Union120
