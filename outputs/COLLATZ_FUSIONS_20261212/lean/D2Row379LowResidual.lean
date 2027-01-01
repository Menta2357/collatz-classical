import CoberturaD2Row379
import Base65FiveResidual

namespace D2Row379LowResidual

open CollatzCharacterBridge CoberturaInverted CoberturaD2Composition
open VecinosResiduals

abbrev first (h : Nat) : Nat := 3 * CoberturaD2Row379.firstIndex h + 1
abbrev second (h : Nat) : Nat := 3 * CoberturaD2Row379.secondIndex h + 1

theorem first_eligible (h : Nat) : LowRank (first h) ∧ Eligible0 (first h) := by
  have value : first h = 1348 + 73728 * h := by
    unfold first CoberturaD2Row379.firstIndex
    omega
  rw [value]
  refine ⟨⟨1, 675 + 36864 * h, by decide, by omega, by omega⟩, ?_, ?_, ?_⟩
  · rintro ⟨m, eq⟩
    omega
  · rintro ⟨m, eq⟩
    omega
  · rintro (⟨a, k, c, atIndex, reserve, phase⟩ | ⟨a, k, c, atIndex, reserve, phase⟩)
    · have aValue : a = 337 + 18432 * h := by omega
      rw [aValue] at reserve
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at reserve phase
        omega
      | succ k =>
        rw [Nat.pow_succ,
          show 2 * (4^k * 4) * c = 8 * (4^k * c) by
            rw [show (8 : Nat) = 2 * 4 by decide]
            ac_rfl] at reserve
        omega
    · omega

theorem second_eligible (h : Nat) : LowRank (second h) ∧ Eligible0 (second h) := by
  have value : second h = 106 + 5832 * h := by
    unfold second CoberturaD2Row379.secondIndex
    omega
  rw [value]
  refine ⟨⟨2, 27 + 1458 * h, by decide, by omega, by omega⟩, ?_, ?_, ?_⟩
  · rintro ⟨m, eq⟩
    omega
  · rintro ⟨m, eq⟩
    omega
  · rintro (⟨a, _, _, atIndex, _, _⟩ | ⟨a, _, _, atIndex, _, _⟩) <;> omega

def parameter (m : Nat) : Nat := 1 + 27 * m
def index (m : Nat) : Nat := 100100 + 2654208 * m

theorem order_and_price (m : Nat) :
    first (parameter m) < index m ∧ second (parameter m) < index m ∧
    0 < X (second (parameter m)) ∧ X (second (parameter m)) < CoberturaD2Row379.origin (parameter m) ∧
    CoberturaD2Row379.origin (parameter m) < Y (index m) := by
  simp only [first, second, parameter, index, CoberturaD2Row379.firstIndex,
    CoberturaD2Row379.secondIndex, CoberturaD2Row379.origin, X, Y]
  omega

theorem original_books (m : Nat) :
    PhysicalBook (Y (index m)) (CoberturaD2Row379.origin (parameter m)) 7 0 0 ∧
    PhysicalBook (X (index m)) (X (second (parameter m))) 12 5 950 := by
  have fromY : Y (index m) = 2702720 + 2^7 * (559872 * m) := by
    unfold Y index
    omega
  have fromX : X (index m) = 300302 + 2^12 * (1944 * m) := by
    unfold X index
    omega
  constructor
  · rw [fromY, show CoberturaD2Row379.origin (parameter m) = 21115 + 3^0 * (559872 * m) by
      unfold CoberturaD2Row379.origin parameter
      omega]
    obtain ⟨step, count, charge⟩ := cylinder 2702720 7 (559872 * m)
    rw [show TerrasClock.orbit 2702720 7 = 21115 by decide,
      show TerrasClock.oddCount 2702720 7 = 0 by decide] at step
    exact ⟨step, count.trans (by decide), charge.trans (by decide)⟩
  · rw [fromX, show X (second (parameter m)) = 17816 + 3^5 * (1944 * m) by
      unfold X second parameter CoberturaD2Row379.secondIndex
      omega]
    obtain ⟨step, count, charge⟩ := cylinder 300302 12 (1944 * m)
    rw [show TerrasClock.orbit 300302 12 = 17816 by decide,
      show TerrasClock.oddCount 300302 12 = 5 by decide] at step
    exact ⟨step, count.trans (by decide), charge.trans (by decide)⟩

theorem eligible_family (m : Nat) : LowRank (index m) ∧ Eligible65 (index m) := by
  rw [show index m = 308 + 324 * (308 + 8192 * m) by unfold index; omega]
  exact rankOne65Eligible _

theorem disjoint_five (m : Nat) :
    (¬ ∃ s, index m = K2Transfer16.u s) ∧
    (¬ ∃ s, index m = K2D12LowResidual.u s) ∧
    (¬ ∃ t, t % 4096 = 3293 ∧ index m = Base65K2.originalIndex t) ∧
    (¬ ∃ s, index m = K2DoubleShadow46R5.u s) ∧
    (¬ ∃ s, index m = D2Row151LowResidual.index s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, eq⟩
    unfold index K2Transfer16.u at eq
    omega
  · rintro ⟨s, eq⟩
    rw [K2D12LowResidual.u_value] at eq
    unfold index at eq
    omega
  · intro member
    obtain ⟨s, eq⟩ := (K2LongParameter.family_iff_parameter _).mpr member
    unfold index K2LongLowResidual.U at eq
    omega
  · rintro ⟨s, eq⟩
    unfold index K2DoubleShadow46R5.u at eq
    omega
  · rintro ⟨s, eq⟩
    unfold index D2Row151LowResidual.index at eq
    omega

private theorem book_convergence {n z j s b : Nat} (book : PhysicalBook n z j s b) :
    Converges z ↔ Converges n := by
  rw [← book.1]
  exact converges_shift n j

theorem transfer_local (m : Nat)
    (below : ∀ i, i < index m → LowRank i → Eligible0 i → Transfer i) :
    Transfer (index m) := by
  intro atX
  let h := parameter m
  obtain ⟨firstLower, secondLower, _⟩ := order_and_price m
  obtain ⟨firstRank, firstEligible⟩ := first_eligible h
  obtain ⟨secondRank, secondEligible⟩ := second_eligible h
  obtain ⟨fromY, fromX⟩ := original_books m
  obtain ⟨fromN, fromFirstY, between⟩ := CoberturaD2Row379.physical_books h
  have atSecondX := (book_convergence fromX).mpr atX
  have atSecondY := below _ secondLower secondRank secondEligible atSecondX
  have atFirstX := (book_convergence between).mp atSecondY
  have atFirstY := below _ firstLower firstRank firstEligible atFirstX
  have atN := (book_convergence fromN).mp ((book_convergence fromFirstY).mpr atFirstY)
  exact (book_convergence fromY).mp atN

theorem transfer_family (base0 : LowResidual0) (m : Nat) : Transfer (index m) :=
  transfer_local m (fun i _ => base0 i)

end D2Row379LowResidual
