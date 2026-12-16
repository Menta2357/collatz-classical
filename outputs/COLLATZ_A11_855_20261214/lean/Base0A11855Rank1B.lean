import Base0A11855Rank1A

namespace Base0A11855Rank1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Complete row 18 in the reachable rank-one dependency DAG. -/
theorem payRow18 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (96+192*j) := by
  have p0 : Transfer (72+144*j) := by
    by_cases parity : j%2=0
    · rw [show 72+144*j=72+96*(3*(j/2)) by omega]
      exact payRow7 rem (3*(j/2))
    · rw [show 72+144*j=24+96*(2+3*(j/2)) by omega]
      exact payRow1 rem (2+3*(j/2))
  have p1 : Transfer (775+1536*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (9304+18432*j) := by
    rw [show 9304+18432*j=88+96*(96+192*j) by omega]
    exact payRow6 rem (96+192*j)
  have p3 : Transfer (12405+24576*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (111651+221184*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p5 : Transfer (2679640+5308416*j) := by
    rw [show 2679640+5308416*j=88+96*(27912+55296*j) by omega]
    exact payRow6 rem (27912+55296*j)
  have p6 : Transfer (4521888+8957952*j) := by
    rw [show 4521888+8957952*j=672+768*(5887+11664*j) by omega]
    exact payRow17 rem (5887+11664*j)
  have p7 : Transfer (6351732+12582912*j) := by
    rw [show 6351732+12582912*j=84+96*(66163+131072*j) by omega]
    exact payRow5 rem (66163+131072*j)
  exact Base0A11855Network.row18 j p0 p1 p2 p3 p4 p5 p6 p7

/-- Complete row 19 in the reachable rank-one dependency DAG. -/
theorem payRow19 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (432+864*j) := by
  have p0 : Transfer (865+1728*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (6925+13824*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (3151960+6291456*j) := by
    rw [show 3151960+6291456*j=88+96*(32832+65536*j) by omega]
    exact payRow6 rem (32832+65536*j)
  exact Base0A11855Network.row19 j p0 p1 p2

/-- Complete row 20 in the reachable rank-one dependency DAG. -/
theorem payRow20 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (192+1152*j) := by
  have p0 : Transfer (385+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (32917+196608*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (32904+196608*j) := by
    rw [show 32904+196608*j=72+96*(342+2048*j) by omega]
    exact payRow7 rem (342+2048*j)
  have p3 : Transfer (20821+124416*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (197416+1179648*j) := by
    rw [show 197416+1179648*j=40+96*(2056+12288*j) by omega]
    exact payRow2 rem (2056+12288*j)
  have p5 : Transfer (296124+1769472*j) := by
    rw [show 296124+1769472*j=60+288*(1028+6144*j) by omega]
    exact payRow14 rem (1028+6144*j)
  have p6 : Transfer (107937765+644972544*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (1078160244+6442450944*j) := by
    rw [show 1078160244+6442450944*j=84+96*(11230835+67108864*j) by omega]
    exact payRow5 rem (11230835+67108864*j)
  exact Base0A11855Network.row20 j p0 p1 p2 p3 p4 p5 p6 p7

/-- Complete row 21 in the reachable rank-one dependency DAG. -/
theorem payRow21 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (576+1152*j) := by
  have p0 : Transfer (432+864*j) := by
    rw [show 432+864*j=432+864*(0+1*j) by omega]
    exact payRow19 rem (0+1*j)
  have p1 : Transfer (2307+4608*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (13845+27648*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (24609+49152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p4 : Transfer (590632+1179648*j) := by
    rw [show 590632+1179648*j=40+96*(6152+12288*j) by omega]
    exact payRow2 rem (6152+12288*j)
  have p5 : Transfer (1453178853+2902376448*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (204353275+408146688*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p7 : Transfer (3269652411+6530347008*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p8 : Transfer (39235828939+78364164096*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p9 : Transfer (2383576608096+4760622968832*j) := by
    rw [show 2383576608096+4760622968832*j=96+192*(12414461500+24794911296*j) by omega]
    exact payRow18 rem (12414461500+24794911296*j)
  have p10 : Transfer (422791622847348+844424930131968*j) := by
    rw [show 422791622847348+844424930131968*j=84+96*(4404079404659+8796093022208*j) by omega]
    exact payRow5 rem (4404079404659+8796093022208*j)
  exact Base0A11855Network.row21 j p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10

/-- Complete row 22 in the reachable rank-one dependency DAG. -/
theorem payRow22 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (960+1152*j) := by
  have p0 : Transfer (1921+2304*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p1 : Transfer (163989+196608*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p2 : Transfer (40993+49152*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p3 : Transfer (983848+1179648*j) := by
    rw [show 983848+1179648*j=40+96*(10248+12288*j) by omega]
    exact payRow2 rem (10248+12288*j)
  have p4 : Transfer (1475772+1769472*j) := by
    rw [show 1475772+1769472*j=60+288*(5124+6144*j) by omega]
    exact payRow14 rem (5124+6144*j)
  have p5 : Transfer (537919461+644972544*j) := by
    apply Base0A11855Outer.payOdd rem <;> omega
  have p6 : Transfer (5373127540+6442450944*j) := by
    rw [show 5373127540+6442450944*j=52+96*(55970078+67108864*j) by omega]
    exact payRow3 rem (55970078+67108864*j)
  exact Base0A11855Network.row22 j p0 p1 p2 p3 p4 p5 p6


private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

theorem pay192mod384 (rem : Base0A11855.Remaining0) (j : Nat) :
    Transfer (192+384*j) := by
  by_cases zero : j%3=0
  · rw [show 192+384*j=192+1152*(j/3) by omega]
    exact payRow20 rem (j/3)
  by_cases one : j%3=1
  · rw [show 192+384*j=576+1152*(j/3) by omega]
    exact payRow21 rem (j/3)
  · rw [show 192+384*j=960+1152*(j/3) by omega]
    exact payRow22 rem (j/3)

theorem pay128 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (128*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      simpa using Base0Rank1_128.transfer0
    have pb : Transfer (96*t) := by
      by_cases four : t%4=0
      · let q := 3*(t/4)
        have smaller : q<t := by dsimp [q]; omega
        have eq : 96*t=128*q := by dsimp [q]; omega
        rw [eq]
        exact ih q smaller
      · by_cases odd : t%2=1
        · rw [show 96*t=96+192*(t/2) by omega]
          exact payRow18 rem (t/2)
        · rw [show 96*t=192+384*(t/4) by omega]
          exact pay192mod384 rem (t/4)
    intro hx
    have hb : Converges (X (96*t)) := by
      have reached := (converges_shift (X (128*t)) 2).mpr hx
      rw [(Base0Rank1_128.highX t).1] at reached
      exact reached
    exact transport (Base0Rank1_128.highYb t)
      (Base0Rank1_128.highYa t) (pb hb)

theorem payDiv96 (rem : Base0A11855.Remaining0) (i : Nat)
    (multiple : 96 ∣ i) : Transfer i := by
  obtain ⟨t,rfl⟩ := multiple
  by_cases four : t%4=0
  · rw [show 96*t=128*(3*(t/4)) by omega]
    exact pay128 rem (3*(t/4))
  · by_cases odd : t%2=1
    · rw [show 96*t=96+192*(t/2) by omega]
      exact payRow18 rem (t/2)
    · rw [show 96*t=192+384*(t/4) by omega]
      exact pay192mod384 rem (t/4)

end Base0A11855Rank1
