import Base0Q12H3EvenComplete
import CollatzResidualBase0Rank0Q12H3Odd
import Base0RankStage1

namespace Base0Q12H3Inputs

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0RankStage1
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

theorem transfer94_96 (clean : CleanOdd) (j : Nat) :
    Transfer (94+96*j) := by
  have p0 : Transfer (378+384*j) := by
    by_cases hr0 : j%3=0
    ·
      have eq : 378+384*j=378+1152*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (0+1*(j/3))
    by_cases hr1 : j%3=1
    ·
      have eq : 378+384*j=762+1152*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer762_1152 clean (0+1*(j/3))
    by_cases hr2 : j%3=2
    ·
      have eq : 378+384*j=1146+1152*(0+1*(j/3)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (0+1*(j/3))
    · have bound : j%3<3 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (54549+55296*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p2 : Transfer (1551627+1572864*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (775812+786432*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (61410+62208*j) := by
    have eq : 61410+62208*j=66+96*(639+648*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (639+648*j)
  have p5 : Transfer (776322+786432*j) := by
    have eq : 776322+786432*j=66+96*(8086+8192*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (8086+8192*j)
  have p6 : Transfer (40936+41472*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p7 : Transfer (48516+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  intro hx
  have h0 := p0 (transport (r94L0 j) (r94R0 j) hx)
  have h1 := p1 (transport (r94L1 j) (r94R1 j) h0)
  have h2 := p2 (transport (r94L2 j) (r94R2 j) h1)
  have h3 := p3 (transport (r94L3 j) (r94R3 j) h2)
  have h4 := p4 (transport (r94L4 j) (r94R4 j) h3)
  have h5 := p5 (transport (r94L5 j) (r94R5 j) h4)
  have h6 := p6 (transport (r94L6 j) (r94R6 j) h5)
  have h7 := p7 (transport (r94L7 j) (r94R7 j) h6)
  exact transport (r94L8 j) (r94R8 j) h7

theorem transfer4546 (clean : CleanOdd) (j : Nat) :
    Transfer (4546+27648*j) := by
  have eq : 4546+27648*j=34+96*(47+288*j) := by omega
  rw [eq]
  exact Base0Q12H3EvenRank2S1.transfer34_96 clean (47+288*j)

theorem evenInputs (clean : CleanOdd) : Base0Q12H3Edges.EvenInputs := by
  refine ⟨Base0Q12H3EvenComplete.transferEven09 clean, ?_, transfer4546 clean⟩
  intro n
  rw [show 94+576*n=94+96*(6*n) by omega]
  exact transfer94_96 clean (6*n)

/-- No transfer on the Q12 support is used as a hypothesis. -/
theorem whole (rem : Base0Q12H3Leaves.OutsideQ) {j h u i : Nat}
    (entry : Base0Q12H3_52.t j+1=2^(h+3)*u) (odd : u%2=1)
    (phase : 3^(h+1)*u=4*i+3) : Transfer (Base0Q12H3_52.a j) := by
  have clean : CleanOdd := Base0Q12H3Leaves.underOutside rem
  exact Base0Q12H3Edges.fullPhase clean (evenInputs clean) entry odd phase

end Base0Q12H3Inputs
