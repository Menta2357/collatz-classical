import OneOddOccupation
import SingleOddCutDensityBridge

/-! A barrier for the explicit R21 witness families, not for all certified
originals. No new convergence, density, capture, or readmission premise. -/
namespace CollatzFusions.F4

open CollatzOccupation CollatzDensityBridge.SingleOddCut

set_option Elab.async false
set_option maxHeartbeats 600000

theorem selectedIndex_le_h {h y i : Nat} (hi : i < h / 2) :
    selectedIndex y i <= h := by
  unfold selectedIndex
  split_ifs <;> omega

private theorem powTwo_mul_even (k u : Nat) (hk : 0 < k) :
    (2^k * u) % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k => simp [pow_succ, Nat.mul_mod]

theorem earlySource_even {L M y : Nat} (hL : 2 <= L) (hM : L+4 <= M) :
    earlySource L M y % 2 = 0 := by
  unfold earlySource
  split_ifs
  · simpa only [Nat.mul_one] using powTwo_mul_even M 1 (by omega)
  · exact powTwo_mul_even (M-L+1) y (by omega)

theorem selectedSource_even {L M y i : Nat} (hi : i < (M-L)/2) :
    oneOddSource (M-L) y (selectedIndex y i) % 2 = 0 := by
  have hj := selectedIndex_le_h (y := y) hi
  unfold oneOddSource
  exact powTwo_mul_even _ _ (by omega)

noncomputable def witnesses (L M : Nat) (S : Finset Nat) : Finset Nat :=
  earlySources L M S ∪ selectedSources L M S

theorem witnesses_even {L M n : Nat} {S : Finset Nat}
    (hL : 2 <= L) (hM : L+4 <= M) (hn : n ∈ witnesses L M S) :
    n % 2 = 0 := by
  rcases Finset.mem_union.mp hn with he | hs
  · obtain ⟨y, _hy, rfl⟩ := Finset.mem_image.mp he
    exact earlySource_even hL hM
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    exact selectedSource_even hi

theorem odd_catalogue_empty {L M : Nat} {S C : Finset Nat}
    (hL : 2 <= L) (hM : L+4 <= M) (hsub : C ⊆ witnesses L M S)
    (hodd : ∀ n ∈ C, n % 2 = 1) : C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have he := witnesses_even hL hM (hsub hn)
  have ho := hodd n hn
  omega

theorem oddCut_card (X : Nat) :
    ((Finset.Icc 1 X).filter (fun n => n % 2 = 1)).card = (X+1)/2 := by
  have he : (Finset.Icc 1 X).filter (fun n => n % 2 = 1) =
      (Finset.range ((X+1)/2)).image (fun i => 2*i+1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      refine ⟨n/2, ?_, ?_⟩ <;> omega
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [he, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    change 2*a+1 = 2*b+1 at hab
    omega

theorem witness_odd_defect_exact {L M X : Nat} {S C : Finset Nat}
    (hL : 2 <= L) (hM : L+4 <= M) (hsub : C ⊆ witnesses L M S)
    (hodd : ∀ n ∈ C, n % 2 = 1) :
    (oddMissing C X).card = (X+1)/2 := by
  rw [odd_catalogue_empty hL hM hsub hodd]
  simpa only [oddMissing, Finset.sdiff_empty] using oddCut_card X

theorem witness_odd_defect_twice {L M X : Nat} {S C : Finset Nat}
    (hL : 2 <= L) (hM : L+4 <= M) (hsub : C ⊆ witnesses L M S)
    (hodd : ∀ n ∈ C, n % 2 = 1) :
    X <= 2 * (oddMissing C X).card := by
  rw [witness_odd_defect_exact hL hM hsub hodd]
  omega

theorem no_small_odd_defect_from_witnesses {L M X : Nat} {S C : Finset Nat}
    (hL : 2 <= L) (hM : L+4 <= M) (hX : 0 < X)
    (hsub : C ⊆ witnesses L M S) (hodd : ∀ n ∈ C, n % 2 = 1)
    (eta : Real) (heta : eta < 1/2) :
    ¬ ((oddMissing C X).card : Real) <= eta * X := by
  have hc : (X : Real) <= 2 * ((oddMissing C X).card : Real) := by
    exact_mod_cast witness_odd_defect_twice hL hM hsub hodd
  have hx : (0 : Real) < X := by exact_mod_cast hX
  intro hsmall
  nlinarith

end CollatzFusions.F4
