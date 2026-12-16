import Base0Q12H3EvenStage2Rest

namespace Base0Q12H3EvenBase96

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

private theorem firstAux (clean : CleanOdd) (j : Nat) :
    Transfer (72+144*j) := by
  by_cases even : j%2=0
  · obtain ⟨n,rfl⟩ : ∃ n, j=2*n := ⟨j/2, by omega⟩
    rw [show 72+144*(2*n)=72+96*(3*n) by omega]
    exact Base0Q12H3EvenStage2.transfer72_96 clean (3*n)
  · obtain ⟨n,rfl⟩ : ∃ n, j=2*n+1 := ⟨j/2, by omega⟩
    rw [show 72+144*(2*n+1)=24+96*(2+3*n) by omega]
    exact Base0Q12H3EvenStage1.transfer24_96 clean (2+3*n)

theorem transfer96_192 (clean : CleanOdd) (j : Nat) :
    Transfer (96+192*j) := by
  have p0 : Transfer (72+144*j) := firstAux clean j
  have p1 : Transfer (775+1536*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (9304+18432*j) := by
    rw [show 9304+18432*j=88+96*(96+192*j) by omega]
    exact Base0Q12H3EvenStage1.transfer88_96 clean (96+192*j)
      (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (12405+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (111651+221184*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (2679640+5308416*j) := by
    rw [show 2679640+5308416*j=88+96*(27912+55296*j) by omega]
    exact Base0Q12H3EvenStage1.transfer88_96 clean (27912+55296*j)
      (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (4521888+8957952*j) := by
    rw [show 4521888+8957952*j=672+768*(5887+11664*j) by omega]
    exact Base0Q12H3EvenStage2Rest.transfer672_768 clean (5887+11664*j)
  have p7 : Transfer (6351732+12582912*j) := by
    rw [show 6351732+12582912*j=84+96*(66163+131072*j) by omega]
    exact Base0Q12H3EvenStage1.transfer84_96 clean (66163+131072*j)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r96_192L0 j) (Base0Rank1_128.r96_192R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r96_192L1 j) (Base0Rank1_128.r96_192R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r96_192L2 j) (Base0Rank1_128.r96_192R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r96_192L3 j) (Base0Rank1_128.r96_192R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r96_192L4 j) (Base0Rank1_128.r96_192R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r96_192L5 j) (Base0Rank1_128.r96_192R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r96_192L6 j) (Base0Rank1_128.r96_192R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r96_192L7 j) (Base0Rank1_128.r96_192R7 j) h6)
  exact transport (Base0Rank1_128.r96_192L8 j) (Base0Rank1_128.r96_192R8 j) h7

end Base0Q12H3EvenBase96
