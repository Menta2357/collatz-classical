import Height267
import K2Mer262

namespace Mer271
open CentralBridge (LiveNow)
open Pivot259 (i j)
open Power263 (ap)

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 700

private theorem bit (a b k : Nat) (odd : b % 2 = 1) :
    (a+b*k)%2 = (a%2+k%2)%2 := by
  rw [Nat.add_mod a, Nat.mul_mod b, odd, Nat.one_mul, Nat.mod_mod]

/-- The parameter used by the active image is even for every exponent. -/
theorem oldEven (s : Nat) : Power263.r s % 2 = 0 := by
  have pos : 1 ≤ Power263.m s :=
    Nat.le_trans (by decide +kernel : 1 ≤ Power263.seed) (Nat.le_add_right _ _)
  have dv : 2 ∣ 2^(Power263.m s) := Nat.pow_dvd_pow 2 pos
  have e := Nat.mod_eq_zero_of_dvd dv
  rw [← Power263.power, bit _ _ _ (by decide +kernel : 3^184%2=1),
      show Power263.x%2=0 by decide +kernel, Nat.zero_add, Nat.mod_mod] at e
  exact e

/-- At the boundary the active destinations have exact height 180. -/
theorem oldHeight (s : Nat) : Height267.Exact 180 (9*Power263.A s+7) := by
  change Height267.Exact 180 (9*i (ap (Power263.r s))+7)
  rw [Height267.exactMod, Height267.book, Nat.pow_succ 2 180, Nat.mul_mod_mul_left,
      bit _ _ _ (by decide +kernel : 3^292%2=1), Height267.baseOdd, oldEven]
  decide +kernel

private theorem oddOfDvd {k : Nat} (dv : 2 ∣ Height267.B + 3^292*k) :
    k%2=1 := by
  have e := Nat.mod_eq_zero_of_dvd dv
  rw [bit _ _ _ (by decide +kernel : 3^292%2=1), Height267.baseOdd] at e
  omega

/-- No power-of-two guard is required on the new parameter. -/
theorem newOdd {h : Nat} (high : 180 < h) (t : Nat) : Height267.R h t % 2 = 1 := by
  have dv : 2^(180+1) ∣ 9*i (ap (Height267.R h t))+7 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 high)
      (Height267.exactHeight (Nat.le_of_lt high) t).1
  rw [Height267.book, Nat.pow_succ 2 180] at dv
  exact oddOfDvd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<2)) dv)

private theorem paramEq (k l : Nat) (eq : i (ap k) = i (ap l)) : k=l := by
  unfold i ap at eq
  have e := Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2048*3^286)
    (Nat.add_left_cancel eq)
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<81*2^169) (Nat.add_left_cancel e)

/-- Independent parameters on the two sides. -/
theorem separate {h : Nat} (high : 180<h) (t s : Nat) :
    Height267.A h t ≠ Power263.A s := by
  intro hit
  have eq := paramEq (Height267.R h t) (Power263.r s) hit
  have odd := newOdd high t
  rw [eq, oldEven] at odd
  exact (by decide : (0:Nat) ≠ 1) odd

theorem align (h t : Nat) :
    Height267.A h t = MER262.i (Height267.R h t) ∧
    Height267.J h t = MER262.j (Height267.R h t) :=
  K2Mer262.align (Height267.R h t)

theorem cross81 (k l : Nat) : j (ap k) ≠ i (ap l) := by
  intro hit
  have eq : j (ap k)%81 = i (ap l)%81 := congrArg (fun z : Nat => z%81) hit
  rw [(Power263.indexAP k).2.1, (Power263.indexAP l).1] at eq
  exact (by decide : (42:Nat) ≠ 15) eq

theorem crossed (h t s : Nat) :
    Height267.J h t ≠ Power263.A s ∧ Power263.J s ≠ Height267.A h t :=
  ⟨cross81 (Height267.R h t) (Power263.r s), cross81 (Power263.r s) (Height267.R h t)⟩

/-- This is a membership test against the frozen K2 mask only. -/
theorem outside {h : Nat} (high : 180<h) (t : Nat) :
    (LiveNow (Height267.A h t) ∧ ¬K2Mer262.Updated (Height267.A h t)) ∧
    (LiveNow (Height267.J h t) ∧ ¬K2Mer262.Updated (Height267.J h t)) := by
  have both := MER262.simultaneous (Height267.R h t)
  rw [← (align h t).1, ← (align h t).2] at both
  refine ⟨⟨both.1.1, ?_⟩, ⟨both.2.1, ?_⟩⟩
  · rintro (p | ⟨s,e⟩)
    · exact both.1.2 p
    · exact separate high t s e
  · rintro (p | ⟨s,e⟩)
    · exact both.2.2 p
    · exact (crossed h t s).1 e

end Mer271
