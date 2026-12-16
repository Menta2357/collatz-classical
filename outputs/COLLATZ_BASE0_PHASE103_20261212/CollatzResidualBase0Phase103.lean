import Base0Phase103

namespace CollatzResidualBase0Phase103
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Regional574
open Base0Reserve15Witness (Outside)
open Base0Phase103 (Phase)
set_option maxHeartbeats 1400000

def Added (i : Nat) : Prop := ∃ x, Phase x ∧ i = w x
def Covered0 (i : Nat) : Prop :=
  CollatzResidualBase0Reserve15Whole.Covered0 i ∨ Added i
def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  rcases h with old | ⟨x,_,rfl⟩
  · exact CollatzResidualBase0Reserve15Whole.support old
  · unfold w; omega

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible (fun c => out (support c))

theorem phase_transfer (base : Outside) {x : Nat} (hx : Phase x) : Transfer (w x) := by
  obtain ⟨z,rfl⟩ := (Base0Phase103.phase_iff x).mp hx
  exact Base0Phase103.transfer base z

theorem all_reserve15 (r : Nat) :
    Base0Reserve15Whole.orig r = w (Base0Phase103.t (25500 + 65536*r)) ∧
    Added (Base0Reserve15Whole.orig r) := by
  have he : Base0Reserve15Whole.t r = Base0Phase103.t (25500 + 65536*r) := by
    unfold Base0Reserve15Whole.t Base0Phase103.t
    simp only [Nat.reducePow]
    omega
  have hw := (Base0Reserve15Whole.historical r).1
  change Base0Reserve15Whole.orig r = w (Base0Reserve15Whole.t r) at hw
  rw [he] at hw
  exact ⟨hw,_,(Base0Phase103.phase_iff _).mpr ⟨_,rfl⟩,hw⟩

def neighbour (j : Nat) := 4 + 2^25*(2*j+1)

theorem neighbour_closed (base : Outside) (j : Nat) :
    let r := neighbour j
    let x := 104451692 + 2^28*r
    Base0Reserve15Whole.orig r = w x ∧ Phase x ∧
    (Base0Reserve15Whole.piv r + 1 = 2^15*Base0Reserve15Whole.e r ∧
      Base0Reserve15Whole.e r % 2 = 1) ∧
    ¬ CollatzResidualBase0Reserve15Witness.Added (w x) ∧
    Added (w x) ∧ Transfer (w x) := by
  intro r x
  have he : x = Base0Phase103.t (25500 + 65536*r) := by
    unfold x Base0Phase103.t
    simp only [Nat.reducePow]
    omega
  have ph := (Base0Phase103.phase_iff x).mpr ⟨_,he⟩
  have hi : Base0Reserve15Whole.orig r = w x := (Base0Reserve15Whole.historical r).1
  refine ⟨hi,ph,(Base0Reserve15Whole.historical r).2.2.2,?_,⟨x,ph,rfl⟩,
    phase_transfer base ph⟩
  rintro ⟨k,hk⟩
  rw [← hi, Base0Reserve15Whole.witness_subsumed] at hk
  unfold Base0Reserve15Whole.orig r neighbour at hk
  simp only [Nat.reducePow] at hk
  omega

theorem remaining_iff : CollatzResidualBase0Reserve15Whole.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rk el free
    exact old i rk el (fun h => free (Or.inl h))
  · intro rest i rk el free
    by_cases h : Added i
    · obtain ⟨x,hx,rfl⟩ := h
      exact phase_transfer (outside rest) hx
    · exact rest i rk el (fun c => c.elim free h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Reserve15Whole.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0Phase103
