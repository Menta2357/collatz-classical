import Base0Q12H3EvenBasesRest

namespace Base0Q12H3EvenRecurrence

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

theorem transfer192mod384 (clean : CleanOdd) (j : Nat) : Transfer (192+384*j) := by
  by_cases zero : j%3=0
  · rw [show 192+384*j=192+1152*(j/3) by omega]
    exact Base0Q12H3EvenBasesRest.transfer192_1152 clean (j/3)
  by_cases one : j%3=1
  · rw [show 192+384*j=576+1152*(j/3) by omega]
    exact Base0Q12H3EvenBasesRest.transfer576_1152 clean (j/3)
  · rw [show 192+384*j=960+1152*(j/3) by omega]
    exact Base0Q12H3EvenBasesRest.transfer960_1152 clean (j/3)

theorem transfer0 : Transfer 0 := Base0Rank1_128.transfer0

theorem transfer128 (clean : CleanOdd) (t : Nat) : Transfer (128*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      simpa using transfer0
    have pb : Transfer (96*t) := by
      by_cases four : t%4=0
      · let q := 3*(t/4)
        have smaller : q<t := by dsimp [q]; omega
        have eq : 96*t=128*q := by dsimp [q]; omega
        rw [eq]
        exact ih q smaller
      · by_cases odd : t%2=1
        · rw [show 96*t=96+192*(t/2) by omega]
          exact Base0Q12H3EvenBase96.transfer96_192 clean (t/2)
        · rw [show 96*t=192+384*(t/4) by omega]
          exact transfer192mod384 clean (t/4)
    intro hx
    have hb : Converges (X (96*t)) := by
      have reached := (converges_shift (X (128*t)) 2).mpr hx
      rw [(Base0Rank1_128.highX t).1] at reached
      exact reached
    exact transport (Base0Rank1_128.highYb t) (Base0Rank1_128.highYa t) (pb hb)

theorem transferDiv96 (clean : CleanOdd) (i : Nat) (multiple : 96 ∣ i) : Transfer i := by
  obtain ⟨t,rfl⟩ := multiple
  by_cases four : t%4=0
  · rw [show 96*t=128*(3*(t/4)) by omega]
    exact transfer128 clean (3*(t/4))
  · by_cases odd : t%2=1
    · rw [show 96*t=96+192*(t/2) by omega]
      exact Base0Q12H3EvenBase96.transfer96_192 clean (t/2)
    · rw [show 96*t=192+384*(t/4) by omega]
      exact transfer192mod384 clean (t/4)

end Base0Q12H3EvenRecurrence
