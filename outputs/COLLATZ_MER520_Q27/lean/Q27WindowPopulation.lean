import Q27OrbitalBound

namespace Q27WindowPopulation

open TerrasClock (orbit oddCount)
open CollatzCharacterBridge.CoberturaInverted (Y)
open Mer272R (A B)
open Q27OrbitalBound (parameter descendInterval)
open Q27OrbitalInstance (V0)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

def cutoff : Nat := 3 ^ 867 + 1
def stride : Nat := 81 * 2 ^ 867
abbrev index (u : Nat) : Nat := B (parameter u)

theorem indexBook (u : Nat) : index u = index 0 + stride * u := by
  change B (parameter u) = B 134338 + (81 * 2 ^ 867) * u
  have highShift : Mer273.high (parameter u) = Mer273.high 134338 + 2 ^ 237 * u := by
    unfold Mer273.high parameter
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc (2 ^ 219) (2 ^ 18) u, ← Nat.pow_add]
  have apShift : Power263.ap (Mer273.high (parameter u)) =
      Power263.ap (Mer273.high 134338) + (81 * 2 ^ 406) * u := by
    rw [highShift]
    unfold Power263.ap
    rw [Nat.mul_add, ← Nat.add_assoc]
    congr 1
    calc
      _ = (81 * (2 ^ 169 * 2 ^ 237)) * u := by ac_rfl
      _ = _ := by rw [← Nat.pow_add]
  unfold B Mer273.J
  rw [apShift]
  unfold Pivot259.j
  rw [Nat.mul_add, ← Nat.add_assoc]
  congr 1
  calc
    _ = (81 * (2 ^ 461 * 2 ^ 406)) * u := by ac_rfl
    _ = _ := by rw [← Nat.pow_add]

private theorem indexAdd (u v : Nat) : index (u + v) = index u + stride * v := by
  rw [indexBook (u + v), indexBook u, Nat.mul_add, ← Nat.add_assoc]

private theorem stridePositive : 0 < stride := by decide +kernel

theorem indexIncreasing : StrictMono index := by
  intro u v order
  rw [indexBook u, indexBook v]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left order stridePositive) _

private theorem consecutive (base step target n : Nat) (stepPositive : 0 < step)
    (baseBelow : base ≤ target) (room : step * n < target) :
    ∃ offset : Nat, ∀ j < n,
      target ≤ base + step * (offset + j) ∧ base + step * (offset + j) < target * 2 := by
  let q := (target - base) / step
  have division := Nat.mod_add_div (target - base) step
  change (target - base) % step + step * q = target - base at division
  have remainder := Nat.mod_lt (target - base) stepPositive
  have startLo : target ≤ base + step * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have startHi : base + step * (q + 1) ≤ target + step := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨q + 1, ?_⟩
  intro j hj
  have steps : step * (j + 1) ≤ step * n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  rw [Nat.mul_add, Nat.mul_one] at steps
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact ⟨Nat.le_trans startLo (Nat.le_add_right _ _), by omega⟩

theorem parameterInterval (k : Nat) (large : 2248 ≤ k) :
    ∃ start : Nat, cutoff ≤ start ∧ ∀ u,
      start ≤ u → u < start + 2 ^ (k - 874) →
        cutoff ≤ u ∧ 2 ^ k ≤ index u ∧ index u < 2 ^ (k + 1) := by
  have first : index cutoff < 2 ^ 2248 := by decide +kernel
  have baseBelow : index cutoff ≤ 2 ^ k :=
    Nat.le_trans (Nat.le_of_lt first) (Nat.pow_le_pow_right (by decide) large)
  have short : stride < 2 ^ 874 := by decide +kernel
  have clock : 874 + (k - 874) = k := Nat.add_sub_of_le (by omega)
  have room : stride * 2 ^ (k - 874) < 2 ^ k := calc
    _ < 2 ^ 874 * 2 ^ (k - 874) := Nat.mul_lt_mul_of_pos_right short (Nat.pow_pos (by decide))
    _ = 2 ^ (874 + (k - 874)) := (Nat.pow_add 2 874 (k - 874)).symm
    _ = _ := congrArg (fun n : Nat => (2 : Nat) ^ n) clock
  obtain ⟨offset, valid⟩ := consecutive (index cutoff) stride (2 ^ k) (2 ^ (k - 874))
    stridePositive baseBelow room
  refine ⟨cutoff + offset, Nat.le_add_right _ _, ?_⟩
  intro u lo hi
  let j := u - (cutoff + offset)
  have jBound : j < 2 ^ (k - 874) := by dsimp [j]; omega
  have linked : cutoff + (offset + j) = u := by dsimp [j]; omega
  have value : index u = index cutoff + stride * (offset + j) := by
    calc
      index u = index (cutoff + (offset + j)) := congrArg index linked.symm
      _ = _ := indexAdd cutoff (offset + j)
  obtain ⟨floor, ceil⟩ := valid j jBound
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) lo, ?_, ?_⟩
  · rwa [value]
  · rwa [value, Nat.pow_succ]

theorem windowDescent (k L N : Nat) (large : 2248 ≤ k)
    (enough : 1104 ≤ L) (level : L ≤ k) (threshold : 2 ^ L ≤ N) :
    let K := 2 ^ (L - 1104)
    let R := k - L + 230
    ∃ pick : Fin K → Nat, Function.Injective pick ∧
      Function.Injective (fun j => index (pick j)) ∧ ∀ j,
      cutoff ≤ pick j ∧ 2 ^ k ≤ index (pick j) ∧ index (pick j) < 2 ^ (k + 1) ∧
      2 ^ R ∣ V0 + 3 ^ 695 * pick j ∧
      0 < orbit (Y (A (parameter (pick j)))) (417 + R) ∧
      orbit (Y (A (parameter (pick j)))) (417 + R) < N ∧
      oddCount (orbit (Y (A (parameter (pick j)))) 417) R = 0 := by
  let K := 2 ^ (L - 1104)
  let R := k - L + 230
  have exponents : (L - 1104) + (k - L + 230) = k - 874 := by omega
  have width : K * 2 ^ R = 2 ^ (k - 874) := calc
    _ = 2 ^ ((L - 1104) + (k - L + 230)) := (Nat.pow_add 2 (L - 1104) (k - L + 230)).symm
    _ = _ := congrArg (fun n : Nat => (2 : Nat) ^ n) exponents
  obtain ⟨start, _, inside⟩ := parameterInterval k large
  have upper : ∀ u, start ≤ u → u < start + K * 2 ^ R →
      B (parameter u) < 2 ^ (k + 1) := by
    intro u lo hi
    rw [width] at hi
    exact (inside u lo hi).2.2
  obtain ⟨pick, distinct, certified⟩ := descendInterval start K k L N level threshold upper
  refine ⟨pick, distinct, indexIncreasing.injective.comp distinct, ?_⟩
  intro j
  obtain ⟨lo, hi, rest⟩ := certified j
  have inOctave : pick j < start + 2 ^ (k - 874) := by
    change pick j < start + K * 2 ^ R at hi
    rwa [width] at hi
  obtain ⟨cut, floor, ceil⟩ := inside (pick j) lo inOctave
  exact ⟨cut, floor, ceil, rest⟩

end Q27WindowPopulation
