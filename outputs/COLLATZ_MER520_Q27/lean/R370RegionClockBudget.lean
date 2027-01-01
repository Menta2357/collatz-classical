import R370RegionEight
import R370DyadicRounding
namespace R370RegionClockBudget
open R370GlobalLeastHard R370RegionEight R370DyadicRounding
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount orbit_succ shortcut)
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1000

theorem price_aux (n : Nat) : 384*243^(115+n)≤256^(115+n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 115+(n+1)=115+n+1 by omega,pow_succ,pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

theorem price (k a : Nat) (hk : 115≤k) (ha : a≤5*k) :
    384*3^a≤2^(8*k) := by
  have he : k=115+(k-115) := by omega
  have hp : 384*243^k≤256^k := by rw [he];exact price_aux _
  calc
    _ ≤ 384*3^(5*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)
    _ = 384*243^k := by rw [pow_mul];norm_num
    _ ≤ 256^k := hp
    _ = _ := by rw [pow_mul];norm_num

theorem orbit_pos (z h : Nat) (hz : 0<z) : 0<orbit z h := by
  induction h with
  | zero => simpa [orbit] using hz
  | succ h ih =>
    rw [orbit_succ]
    unfold shortcut
    split <;> omega

theorem budget_bound (i z h : Nat) (hi : 0<i) (hz : z+2^h≤48*i)
    (hp : 384*3^oddCount z h≤2^h) : 8*(orbit z h+1)≤i := by
  have b := orbit_book_bound z h
  have h1 := Nat.mul_le_mul_left 8 b
  have h2 := Nat.mul_le_mul_left (8*3^oddCount z h) hz
  have h3 := Nat.mul_le_mul_right i hp
  have hh : 2^h*(8*(orbit z h+1))≤2^h*i := by
    calc
      _ = 8*(2^h*(orbit z h+1)) := by ring
      _ ≤ 8*(3^oddCount z h*(z+2^h)) := h1
      _ = 8*3^oddCount z h*(z+2^h) := by ring
      _ ≤ 8*3^oddCount z h*(48*i) := h2
      _ = (384*3^oddCount z h)*i := by ring
      _ ≤ _ := h3
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

theorem binary_region (i k : Nat) (small : ∀ j<i,¬Hard j) (hk : 115≤k)
    (hi : 2^(8*k)≤i)
    (hx : oddCount (X i) (8*k)≤5*k)
    (hy : oddCount (Y i) (8*k)≤5*k) : ¬Hard i := by
  apply exclude_by_region8 i (8*k) (8*k) small
  · exact orbit_pos _ _ (by unfold X;omega)
  · exact orbit_pos _ _ (by unfold Y;omega)
  · apply budget_bound i (X i) (8*k)
    · have h : 0<2^(8*k) := by positivity
      omega
    · unfold X
      have h : 0<2^(8*k) := by positivity
      omega
    · exact price k _ hk hx
  · apply budget_bound i (Y i) (8*k)
    · have h : 0<2^(8*k) := by positivity
      omega
    · unfold Y
      have h : 0<2^(8*k) := by positivity
      omega
    · exact price k _ hk hy
end R370RegionClockBudget
