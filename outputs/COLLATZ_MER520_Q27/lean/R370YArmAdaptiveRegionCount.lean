import R370RegionNineSixteenthsYOnly
import R370ParityMoment
import R370RegionClockBudget
namespace R370YArmAdaptiveRegionCount
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths
open TerrasClock (orbit shortcut oddCount orbit_succ)
set_option maxHeartbeats 1500000
-- Rounding lemma from PrincipalRegionSelector, independent reimport below.
theorem rounded (z h : Nat) :
    3*2^h*orbit z h < 3^oddCount z h*(3*z+2^h) := by
  induction h with
  | zero => simp [orbit,oddCount]
  | succ h ih =>
    rw [orbit_succ]
    change 3*2^(h+1)*shortcut (orbit z h) <
      3^(oddCount z h+(if orbit z h%2=1 then 1 else 0))*(3*z+2^(h+1))
    have hpow : 1 ≤ 3^oddCount z h := by
      have hp : 0 < 3^oddCount z h := by positivity
      omega
    have pay := Nat.mul_le_mul_right (2^h) hpow
    by_cases hz : orbit z h%2=1
    · have eq := TerrasClock.shortcut_odd (x:=orbit z h) hz
      have val : 2*shortcut (orbit z h) = 3*orbit z h+1 := by omega
      simp only [if_pos hz,pow_succ]
      nlinarith only [ih,pay,Nat.mul_le_mul_left (2^h) val.le]
    · have he := TerrasClock.shortcut_even (x:=orbit z h) (by omega)
      have val : 2*shortcut (orbit z h) = orbit z h := by omega
      simp only [if_neg hz,Nat.add_zero,pow_succ]
      nlinarith only [ih,Nat.mul_le_mul_left (2^h) val.le,
        Nat.zero_le (3^oddCount z h * 2^h)]


/-- One-arm budget: under lower Joined, Y needs 16 rather than 28. -/
theorem yCount (i h : Nat) (big : 36≤i) (scale : 2^h≤i)
    (price : 16*3^oddCount (Y i) h≤2^h)
    (sm : ∀j<i,¬Hard j) : Converges (Y i) := by
  let z := orbit (Y i) h
  have p := rounded (Y i) h
  have cap : 3*Y i+2^h≤84*i := by unfold Y;omega
  have a := Nat.mul_le_mul_left (3^oddCount (Y i) h) cap
  have b := Nat.mul_le_mul_right (84*i) price
  have c : 4*z*2^h < 7*i*2^h := by
    dsimp [z]
    nlinarith only [p,a,b]
  have lt : 4*z<7*i := Nat.lt_of_mul_lt_mul_right c
  have reg : 9*(z+1)≤16*i := by omega
  apply (converges_shift (Y i) h).mp
  exact regionNineSixteenths _ sm _ (R370RegionClockBudget.orbit_pos _ _ (by unfold Y;omega)) reg

theorem excludeY (i h : Nat) (big : 36≤i) (scale : 2^h≤i)
    (price : 16*3^oddCount (Y i) h≤2^h)
    (sm : ∀j<i,¬Hard j) (xc : Converges (X i)) : ¬Hard i :=
  R370RegionNineSixteenthsYOnly.arms_exclude i xc (yCount i h big scale price sm)
end R370YArmAdaptiveRegionCount
