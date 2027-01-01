import PivotData259
import P53Bridge73

namespace Mer265
open Pivot259 (i j)
open P53Balance (weights522 newRank NewDown)

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512

theorem upper1137 : AutoRank.high weights522 1137 2048 = 1 := by decide +kernel

theorem weight1137 {x : Nat} (hx : x % 2048 = 1137) :
    AutoRank.wt weights522 x = 1 := by
  have e := Nat.mod_add_div x 2048
  rw [hx] at e
  have h := AutoRank.upper weights522 1137 2048 (x / 2048)
  rw [e, upper1137] at h
  exact Nat.le_antisymm h (AutoRank.baseBound _ _)

theorem weights (n : Nat) :
    AutoRank.wt weights522 (i n) = 1 ∧ AutoRank.wt weights522 (j n) = 1 :=
  ⟨weight1137 (Pivot259.phase n).2.1, weight1137 (Pivot259.phase n).1⟩

theorem margin (n : Nat) : 4096 * (2 * j n + 1) < 729 * (2 * i n + 1) := by
  unfold i j
  omega

theorem down (n : Nat) : NewDown (i n) (j n) := by
  unfold NewDown newRank AutoRank.rank
  rw [(weights n).1, (weights n).2, Nat.one_mul, Nat.one_mul]
  exact margin n

end Mer265
