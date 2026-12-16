import Base0Q12H3EvenBridge66
import Base0Rank1Complete

namespace Base0Q12H3EvenStage1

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

theorem transfer12_96 (clean : CleanOdd) (j : Nat) (noQ0 : ∀ q, 9+72*j≠Base0Corte58Q12.aQ q) :
    Transfer (12+96*j) := by
  have p0 : Transfer (9+72*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    noQ0
  have p1 : Transfer (103+768*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (465+3456*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (8383+62208*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (134139+995328*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (238425+1769472*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (5587+41472*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (309+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (3303+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r12_96L0 j) (Base0Rank1_128.r12_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r12_96L1 j) (Base0Rank1_128.r12_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r12_96L2 j) (Base0Rank1_128.r12_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r12_96L3 j) (Base0Rank1_128.r12_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r12_96L4 j) (Base0Rank1_128.r12_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r12_96L5 j) (Base0Rank1_128.r12_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r12_96L6 j) (Base0Rank1_128.r12_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r12_96L7 j) (Base0Rank1_128.r12_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r12_96L8 j) (Base0Rank1_128.r12_96R8 j) h7)
  exact transport (Base0Rank1_128.r12_96L9 j) (Base0Rank1_128.r12_96R9 j) h8

theorem transfer24_96 (clean : CleanOdd) (j : Nat) :
    Transfer (24+96*j) := by
  have p0 : Transfer (49+192*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (172005+663552*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (21499+82944*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (6361+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (50893+196608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (1341+5184*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (25441+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (128797+497664*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p8 : Transfer (76323+294912*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r24_96L0 j) (Base0Rank1_128.r24_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r24_96L1 j) (Base0Rank1_128.r24_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r24_96L2 j) (Base0Rank1_128.r24_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r24_96L3 j) (Base0Rank1_128.r24_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r24_96L4 j) (Base0Rank1_128.r24_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r24_96L5 j) (Base0Rank1_128.r24_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r24_96L6 j) (Base0Rank1_128.r24_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r24_96L7 j) (Base0Rank1_128.r24_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r24_96L8 j) (Base0Rank1_128.r24_96R8 j) h7)
  exact transport (Base0Rank1_128.r24_96L9 j) (Base0Rank1_128.r24_96R9 j) h8

theorem transfer40_96 (clean : CleanOdd) (j : Nat) :
    Transfer (40+96*j) := by
  have p0 : Transfer (81+192*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (188389+442368*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (23547+55296*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (31389+73728*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (41851+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (20923+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (41817+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (979+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r40_96L0 j) (Base0Rank1_128.r40_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r40_96L1 j) (Base0Rank1_128.r40_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r40_96L2 j) (Base0Rank1_128.r40_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r40_96L3 j) (Base0Rank1_128.r40_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r40_96L4 j) (Base0Rank1_128.r40_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r40_96L5 j) (Base0Rank1_128.r40_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r40_96L6 j) (Base0Rank1_128.r40_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r40_96L7 j) (Base0Rank1_128.r40_96R7 j) h6)
  exact transport (Base0Rank1_128.r40_96L8 j) (Base0Rank1_128.r40_96R8 j) h7

theorem transfer52_96 (clean : CleanOdd) (j : Nat) :
    Transfer (52+96*j) := by
  have p0 : Transfer (2545+4608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (20365+36864*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (183291+331776*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (40725+73728*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (7635+13824*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (211+384*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r52_96L0 j) (Base0Rank1_128.r52_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r52_96L1 j) (Base0Rank1_128.r52_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r52_96L2 j) (Base0Rank1_128.r52_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r52_96L3 j) (Base0Rank1_128.r52_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r52_96L4 j) (Base0Rank1_128.r52_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r52_96L5 j) (Base0Rank1_128.r52_96R5 j) h4)
  exact transport (Base0Rank1_128.r52_96L6 j) (Base0Rank1_128.r52_96R6 j) h5

theorem transfer76_96 (clean : CleanOdd) (j : Nat) :
    Transfer (76+96*j) := by
  have p0 : Transfer (57+72*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (615+768*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (2461+3072*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (1845+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (19687+24576*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r76_96L0 j) (Base0Rank1Complete.r76_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r76_96L1 j) (Base0Rank1Complete.r76_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r76_96L2 j) (Base0Rank1Complete.r76_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1Complete.r76_96L3 j) (Base0Rank1Complete.r76_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1Complete.r76_96L4 j) (Base0Rank1Complete.r76_96R4 j) h3)
  exact transport (Base0Rank1Complete.r76_96L5 j) (Base0Rank1Complete.r76_96R5 j) h4

theorem transfer84_96 (clean : CleanOdd) (j : Nat) :
    Transfer (84+96*j) := by
  have p0 : Transfer (4081+4608*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p1 : Transfer (32653+36864*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (293883+331776*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (65301+73728*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (12243+13824*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (339+384*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r84_96L0 j) (Base0Rank1_128.r84_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r84_96L1 j) (Base0Rank1_128.r84_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r84_96L2 j) (Base0Rank1_128.r84_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r84_96L3 j) (Base0Rank1_128.r84_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r84_96L4 j) (Base0Rank1_128.r84_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r84_96L5 j) (Base0Rank1_128.r84_96R5 j) h4)
  exact transport (Base0Rank1_128.r84_96L6 j) (Base0Rank1_128.r84_96R6 j) h5

theorem transfer88_96 (clean : CleanOdd) (j : Nat) (noQ0 : ∀ q, 177+192*j≠Base0Corte58Q12.aQ q) :
    Transfer (88+96*j) := by
  have p0 : Transfer (177+192*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    noQ0
  have p1 : Transfer (614373+663552*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (76795+82944*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (68253+73728*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p4 : Transfer (91003+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p5 : Transfer (45499+49152*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p6 : Transfer (90969+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p7 : Transfer (2131+2304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r88_96L0 j) (Base0Rank1_128.r88_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r88_96L1 j) (Base0Rank1_128.r88_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r88_96L2 j) (Base0Rank1_128.r88_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r88_96L3 j) (Base0Rank1_128.r88_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r88_96L4 j) (Base0Rank1_128.r88_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r88_96L5 j) (Base0Rank1_128.r88_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r88_96L6 j) (Base0Rank1_128.r88_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r88_96L7 j) (Base0Rank1_128.r88_96R7 j) h6)
  exact transport (Base0Rank1_128.r88_96L8 j) (Base0Rank1_128.r88_96R8 j) h7

theorem row12Collision (j : Nat) :
    (∃ q, 9+72*j=Base0Corte58Q12.aQ q) ↔
    ∃ q, j=621+1297036692682702848*q := by
  constructor
  · rintro ⟨q,eq⟩
    unfold Base0Corte58Q12.aQ at eq
    exact ⟨q,by omega⟩
  · rintro ⟨q,rfl⟩
    refine ⟨q,?_⟩
    unfold Base0Corte58Q12.aQ
    omega

theorem row88Collision (j : Nat) :
    (∃ q, 177+192*j=Base0Corte58Q12.aQ q) ↔
    ∃ q, j=232+486388759756013568*q := by
  constructor
  · rintro ⟨q,eq⟩
    unfold Base0Corte58Q12.aQ at eq
    exact ⟨q,by omega⟩
  · rintro ⟨q,rfl⟩
    refine ⟨q,?_⟩
    unfold Base0Corte58Q12.aQ
    omega

theorem transfer12_guard (clean : CleanOdd) (j : Nat)
    (phase : j%1297036692682702848≠621) : Transfer (12+96*j) := by
  apply transfer12_96 clean j
  intro q eq
  have hit : ∃ q, 9+72*j=Base0Corte58Q12.aQ q := ⟨q,eq⟩
  obtain ⟨w,form⟩ := (row12Collision j).mp hit
  omega

theorem transfer88_guard (clean : CleanOdd) (j : Nat)
    (phase : j%486388759756013568≠232) : Transfer (88+96*j) := by
  apply transfer88_96 clean j
  intro q eq
  have hit : ∃ q, 177+192*j=Base0Corte58Q12.aQ q := ⟨q,eq⟩
  obtain ⟨w,form⟩ := (row88Collision j).mp hit
  omega

end Base0Q12H3EvenStage1
