import Base0Q12H3EvenExtension

namespace Base0Q12H3EvenRank1Selector

open CollatzCharacterBridge.CoberturaInverted
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def NoBad12 (i : Nat) : Prop := ∀ q, i ≠ 59628+124515522497539473408*q
def NoBad88 (i : Nat) : Prop := ∀ q, i ≠ 22360+46693320936577302528*q

theorem transferMult4 (clean : CleanOdd) (i : Nat)
    (div4 : i%4=0) (phase : i%3≠2)
    (no12 : NoBad12 i) (no88 : NoBad88 i) : Transfer i := by
  by_cases hp0 : i%96=0
  ·
    exact Base0Q12H3EvenRecurrence.transferDiv96 clean i (by omega)
  by_cases hp4 : i%96=4
  ·
    let m := i/96
    by_cases hs0 : m%18=0
    ·
      have eq : i=4+288*(0+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer4_288 clean (0+6*(m/18))
    by_cases hs1 : m%18=1
    ·
      have eq : i=100+192*(0+9*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer100_192 clean (0+9*(m/18))
    by_cases hs2 : m%18=2
    ·
      have eq : i=196+288*(0+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer196_288 clean (0+6*(m/18))
    by_cases hs3 : m%18=3
    ·
      have eq : i=4+288*(1+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer4_288 clean (1+6*(m/18))
    by_cases hs4 : m%18=4
    ·
      have eq : i=388+1728*(0+1*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer388_1728 clean (0+1*(m/18))
    by_cases hs5 : m%18=5
    ·
      have eq : i=196+288*(1+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer196_288 clean (1+6*(m/18))
    by_cases hs6 : m%18=6
    ·
      have eq : i=4+288*(2+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer4_288 clean (2+6*(m/18))
    by_cases hs7 : m%18=7
    ·
      have eq : i=100+192*(3+9*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer100_192 clean (3+9*(m/18))
    by_cases hs8 : m%18=8
    ·
      have eq : i=196+288*(2+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer196_288 clean (2+6*(m/18))
    by_cases hs9 : m%18=9
    ·
      have eq : i=4+288*(3+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer4_288 clean (3+6*(m/18))
    by_cases hs10 : m%18=10
    ·
      have eq : i=964+1728*(0+1*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer964_1728 clean (0+1*(m/18))
    by_cases hs11 : m%18=11
    ·
      have eq : i=196+288*(3+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer196_288 clean (3+6*(m/18))
    by_cases hs12 : m%18=12
    ·
      have eq : i=4+288*(4+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer4_288 clean (4+6*(m/18))
    by_cases hs13 : m%18=13
    ·
      have eq : i=100+192*(6+9*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer100_192 clean (6+9*(m/18))
    by_cases hs14 : m%18=14
    ·
      have eq : i=196+288*(4+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer196_288 clean (4+6*(m/18))
    by_cases hs15 : m%18=15
    ·
      have eq : i=4+288*(5+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer4_288 clean (5+6*(m/18))
    by_cases hs16 : m%18=16
    ·
      have eq : i=1540+1728*(0+1*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer1540_1728 clean (0+1*(m/18))
    by_cases hs17 : m%18=17
    ·
      have eq : i=196+288*(5+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer196_288 clean (5+6*(m/18))
    · have bound : m%18<18 := Nat.mod_lt _ (by decide)
      omega
  by_cases hp12 : i%96=12
  ·
    have eq : i=12+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer12_96 clean (i/96) (by
      intro q hit
      have bad : i = 59628+124515522497539473408*q := by
        unfold Base0Corte58Q12.aQ at hit
        omega
      exact no12 q bad)
  by_cases hp16 : i%96=16
  ·
    have eq : i=16+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenExtension.transfer16_96 clean (i/96)
  by_cases hp24 : i%96=24
  ·
    have eq : i=24+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer24_96 clean (i/96)
  by_cases hp28 : i%96=28
  ·
    have eq : i=28+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenExtension.transfer28_96 clean (i/96)
  by_cases hp36 : i%96=36
  ·
    let m := i/96
    by_cases hs0 : m%18=0
    ·
      have eq : i=36+288*(0+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_288 clean (0+6*(m/18))
    by_cases hs1 : m%18=1
    ·
      have eq : i=132+1728*(0+1*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer132_1728 clean (0+1*(m/18))
    by_cases hs2 : m%18=2
    ·
      have eq : i=228+288*(0+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer228_288 clean (0+6*(m/18))
    by_cases hs3 : m%18=3
    ·
      have eq : i=36+288*(1+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_288 clean (1+6*(m/18))
    by_cases hs4 : m%18=4
    ·
      have eq : i=36+192*(2+9*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_192 clean (2+9*(m/18))
    by_cases hs5 : m%18=5
    ·
      have eq : i=228+288*(1+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer228_288 clean (1+6*(m/18))
    by_cases hs6 : m%18=6
    ·
      have eq : i=36+288*(2+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_288 clean (2+6*(m/18))
    by_cases hs7 : m%18=7
    ·
      have eq : i=708+1728*(0+1*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer708_1728 clean (0+1*(m/18))
    by_cases hs8 : m%18=8
    ·
      have eq : i=228+288*(2+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer228_288 clean (2+6*(m/18))
    by_cases hs9 : m%18=9
    ·
      have eq : i=36+288*(3+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_288 clean (3+6*(m/18))
    by_cases hs10 : m%18=10
    ·
      have eq : i=36+192*(5+9*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_192 clean (5+9*(m/18))
    by_cases hs11 : m%18=11
    ·
      have eq : i=228+288*(3+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer228_288 clean (3+6*(m/18))
    by_cases hs12 : m%18=12
    ·
      have eq : i=36+288*(4+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_288 clean (4+6*(m/18))
    by_cases hs13 : m%18=13
    ·
      have eq : i=1284+1728*(0+1*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer1284_1728 clean (0+1*(m/18))
    by_cases hs14 : m%18=14
    ·
      have eq : i=228+288*(4+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer228_288 clean (4+6*(m/18))
    by_cases hs15 : m%18=15
    ·
      have eq : i=36+288*(5+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_288 clean (5+6*(m/18))
    by_cases hs16 : m%18=16
    ·
      have eq : i=36+192*(8+9*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer36_192 clean (8+9*(m/18))
    by_cases hs17 : m%18=17
    ·
      have eq : i=228+288*(5+6*(m/18)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer228_288 clean (5+6*(m/18))
    · have bound : m%18<18 := Nat.mod_lt _ (by decide)
      omega
  by_cases hp40 : i%96=40
  ·
    have eq : i=40+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer40_96 clean (i/96)
  by_cases hp48 : i%96=48
  ·
    have eq : i=48+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenExtension.transfer48_96 clean (i/96)
  by_cases hp52 : i%96=52
  ·
    have eq : i=52+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer52_96 clean (i/96)
  by_cases hp60 : i%96=60
  ·
    have eq : i=60+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenExtension.transfer60_96 clean (i/96)
  by_cases hp64 : i%96=64
  ·
    let m := i/96
    by_cases hs0 : m%12=0
    ·
      have eq : i=64+1152*(0+1*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer64_1152 clean (0+1*(m/12))
    by_cases hs1 : m%12=1
    ·
      have eq : i=160+384*(0+3*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer160_384 clean (0+3*(m/12))
    by_cases hs2 : m%12=2
    ·
      have eq : i=0+128*(2+9*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      simpa using Base0Q12H3EvenRecurrence.transfer128 clean (2+9*(m/12))
    by_cases hs3 : m%12=3
    ·
      have eq : i=352+384*(0+3*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer352_384 clean (0+3*(m/12))
    by_cases hs4 : m%12=4
    ·
      have eq : i=448+1152*(0+1*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer448_1152 clean (0+1*(m/12))
    by_cases hs5 : m%12=5
    ·
      have eq : i=160+384*(1+3*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer160_384 clean (1+3*(m/12))
    by_cases hs6 : m%12=6
    ·
      have eq : i=0+128*(5+9*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      simpa using Base0Q12H3EvenRecurrence.transfer128 clean (5+9*(m/12))
    by_cases hs7 : m%12=7
    ·
      have eq : i=352+384*(1+3*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer352_384 clean (1+3*(m/12))
    by_cases hs8 : m%12=8
    ·
      have eq : i=832+1152*(0+1*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer832_1152 clean (0+1*(m/12))
    by_cases hs9 : m%12=9
    ·
      have eq : i=160+384*(2+3*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer160_384 clean (2+3*(m/12))
    by_cases hs10 : m%12=10
    ·
      have eq : i=0+128*(8+9*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      simpa using Base0Q12H3EvenRecurrence.transfer128 clean (8+9*(m/12))
    by_cases hs11 : m%12=11
    ·
      have eq : i=352+384*(2+3*(m/12)) := by dsimp [m] at *; omega
      rw [eq]
      exact Base0Q12H3EvenExtension.transfer352_384 clean (2+3*(m/12))
    · have bound : m%12<12 := Nat.mod_lt _ (by decide)
      omega
  by_cases hp72 : i%96=72
  ·
    have eq : i=72+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage2.transfer72_96 clean (i/96)
  by_cases hp76 : i%96=76
  ·
    have eq : i=76+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer76_96 clean (i/96)
  by_cases hp84 : i%96=84
  ·
    have eq : i=84+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer84_96 clean (i/96)
  by_cases hp88 : i%96=88
  ·
    have eq : i=88+96*(i/96) := by omega
    rw [eq]
    exact Base0Q12H3EvenStage1.transfer88_96 clean (i/96) (by
      intro q hit
      have bad : i = 22360+46693320936577302528*q := by
        unfold Base0Corte58Q12.aQ at hit
        omega
      exact no88 q bad)
  · omega

end Base0Q12H3EvenRank1Selector
