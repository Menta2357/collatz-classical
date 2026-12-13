import Base0Q12H3EvenStage1

namespace Base0Q12H3EvenStage2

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

theorem transfer72_96 (clean : CleanOdd) (j : Nat) :
    Transfer (72+96*j) := by
  have p0 : Transfer (145+192*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (335845+442368*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (41979+55296*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (3496+4608*j) := by
    have eq : (3496+4608*j)=40+96*(36+48*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (36+48*j)
  have p4 : Transfer (149176+196608*j) := by
    have eq : (149176+196608*j)=88+96*(1553+2048*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer88_96 clean (1553+2048*j) (by intro q h; unfold Base0Corte58Q12.aQ at h; omega)
  have p5 : Transfer (223764+294912*j) := by
    have eq : (223764+294912*j)=84+96*(2330+3072*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer84_96 clean (2330+3072*j)
  have p6 : Transfer (37293+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (167821+221184*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (1510395+1990656*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p9 : Transfer (15732+20736*j) := by
    have eq : (15732+20736*j)=84+96*(163+216*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer84_96 clean (163+216*j)
  have p10 : Transfer (1747+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r72_96L0 j) (Base0Rank1_128.r72_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r72_96L1 j) (Base0Rank1_128.r72_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r72_96L2 j) (Base0Rank1_128.r72_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r72_96L3 j) (Base0Rank1_128.r72_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r72_96L4 j) (Base0Rank1_128.r72_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r72_96L5 j) (Base0Rank1_128.r72_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r72_96L6 j) (Base0Rank1_128.r72_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r72_96L7 j) (Base0Rank1_128.r72_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r72_96L8 j) (Base0Rank1_128.r72_96R8 j) h7)
  have h9 := p9 (transport (Base0Rank1_128.r72_96L9 j) (Base0Rank1_128.r72_96R9 j) h8)
  have h10 := p10 (transport (Base0Rank1_128.r72_96L10 j) (Base0Rank1_128.r72_96R10 j) h9)
  exact transport (Base0Rank1_128.r72_96L11 j) (Base0Rank1_128.r72_96R11 j) h10

end Base0Q12H3EvenStage2
