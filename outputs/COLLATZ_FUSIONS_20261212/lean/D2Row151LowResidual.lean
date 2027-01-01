import CoberturaD2RestOneTable
import K2LongParameter

namespace D2Row151LowResidual

open CollatzCharacterBridge CoberturaInverted CoberturaD2Composition
open CoberturaD2FiniteChain
open CoberturaD2RestOneTable (checkCode)
open VecinosResiduals

theorem table_entry :
    (checkCode 151 334).map (fun (word, z) => (word.startsAtM, z)) =
      some (false, ⟨76, 10368⟩) := by decide

private theorem eligible {u : Nat} (phase : u % 4 = 2 ∨ u % 4 = 3)
    (ternary : (u + 1) % 3 ≠ 0) (reserve : (u + 1) % 8192 ≠ 0) :
    Eligible0 u := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, eq⟩
    omega
  · rintro ⟨a, eq⟩
    omega
  · rintro (⟨a, _, _, eq, _, _⟩ | ⟨a, _, _, eq, _, _⟩) <;> omega

theorem row_indices (h : Nat) :
    (LowRank (3 * Row151.firstIndex h + 1) ∧ Eligible0 (3 * Row151.firstIndex h + 1)) ∧
    (LowRank (3 * Row151.secondIndex h + 1) ∧ Eligible0 (3 * Row151.secondIndex h + 1)) ∧
    (LowRank (3 * Row151.thirdIndex h + 1) ∧ Eligible0 (3 * Row151.thirdIndex h + 1)) := by
  simp only [Row151.firstIndex, Row151.secondIndex, Row151.thirdIndex]
  exact ⟨⟨⟨3, 135 + 18432 * h, by decide, by omega, by omega⟩,
      eligible (Or.inl (by omega)) (by omega) (by omega)⟩,
    ⟨⟨0, 12969 + 1769472 * h, by decide, by omega, by omega⟩,
      eligible (Or.inr (by omega)) (by omega) (by omega)⟩,
    ⟨⟨2, 4323 + 589824 * h, by decide, by omega, by omega⟩,
      eligible (Or.inl (by omega)) (by omega) (by omega)⟩⟩

private theorem book_convergence {n z j s b : Nat} (book : PhysicalBook n z j s b) :
    Converges z ↔ Converges n := by
  rw [← book.1]
  exact converges_shift n j

theorem row_converges (base0 : LowResidual0) (h : Nat)
    (finish : Converges (Row151.terminal h)) : Converges (Row151.origin h) := by
  obtain ⟨⟨rank1, eligible1⟩, ⟨rank2, eligible2⟩, ⟨rank3, eligible3⟩⟩ := row_indices h
  obtain ⟨na, ya, xb, yb, xc, yc, xz⟩ := Row151.physical_books h
  have atX3 := (book_convergence xz).mp finish
  have atY3 := base0 _ rank3 eligible3 atX3
  have atX2 := (book_convergence xc).mp ((book_convergence yc).mpr atY3)
  have atY2 := base0 _ rank2 eligible2 atX2
  have atX1 := (book_convergence xb).mp ((book_convergence yb).mpr atY2)
  have atY1 := base0 _ rank1 eligible1 atX1
  exact (book_convergence na).mp ((book_convergence ya).mpr atY1)

def h (m : Nat) : Nat := 5 + 27 * m

def index (m : Nat) : Nat := 30764 + 165888 * m

theorem original_books (m : Nat) :
    PhysicalBook (Y (index m)) (Row151.origin (h m)) 3 0 0 ∧
    PhysicalBook (X (index m)) (Row151.terminal (h m)) 4 2 10 := by
  have fromY : Y (index m) = 830648 + 2^3 * (559872 * m) := by
    unfold Y index
    omega
  have fromX : X (index m) = 92294 + 2^4 * (31104 * m) := by
    unfold X index
    omega
  constructor
  · rw [fromY, show Row151.origin (h m) = 103831 + 3^0 * (559872 * m) by
      unfold h Row151.origin
      omega]
    obtain ⟨step, count, charge⟩ := cylinder 830648 3 (559872 * m)
    rw [show TerrasClock.orbit 830648 3 = 103831 by decide,
      show TerrasClock.oddCount 830648 3 = 0 by decide] at step
    exact ⟨step, count.trans (by decide), charge.trans (by decide)⟩
  · rw [fromX, show Row151.terminal (h m) = 51916 + 3^2 * (31104 * m) by
      unfold h Row151.terminal
      omega]
    obtain ⟨step, count, charge⟩ := cylinder 92294 4 (31104 * m)
    rw [show TerrasClock.orbit 92294 4 = 51916 by decide,
      show TerrasClock.oddCount 92294 4 = 2 by decide] at step
    exact ⟨step, count.trans (by decide), charge.trans (by decide)⟩

theorem prices (m : Nat) :
    0 < Row151.terminal (h m) ∧ Row151.terminal (h m) < Row151.origin (h m) ∧
    Row151.origin (h m) < Y (index m) ∧
    Y (index m) < Y (3 * Row151.firstIndex (h m) + 1) ∧
    Y (index m) < Y (3 * Row151.secondIndex (h m) + 1) ∧
    Y (index m) < Y (3 * Row151.thirdIndex (h m) + 1) := by
  simp only [h, index, Y, Row151.terminal, Row151.origin,
    Row151.firstIndex, Row151.secondIndex, Row151.thirdIndex]
  omega

theorem eligible_family (m : Nat) : LowRank (index m) ∧ Eligible65 (index m) := by
  rw [show index m = 308 + 324 * (94 + 512 * m) by unfold index; omega]
  exact rankOne65Eligible _

theorem disjoint_previous (m : Nat) :
    (¬ ∃ s, index m = K2Transfer16.u s) ∧
    (¬ ∃ s, index m = K2D12LowResidual.u s) ∧
    (¬ ∃ t, t % 4096 = 3293 ∧ index m = Base65K2.originalIndex t) := by
  refine ⟨?_, ?_, ?_⟩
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

theorem transfer_family (base0 : LowResidual0) (m : Nat) : Transfer (index m) := by
  intro atX
  obtain ⟨fromY, fromX⟩ := original_books m
  have atTerminal := (book_convergence fromX).mpr atX
  exact (book_convergence fromY).mp (row_converges base0 (h m) atTerminal)

end D2Row151LowResidual
