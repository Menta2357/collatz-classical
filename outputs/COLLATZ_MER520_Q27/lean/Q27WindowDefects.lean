import Q27WindowPopulation

namespace Q27WindowDefects

open TerrasClock (orbit oddCount oddCount_add)
open CollatzCharacterBridge.CoberturaInverted (Y cylinder)
open Mer272R (A B)
open Q27OrbitalBound (parameter)
open Q27OrbitalInstance (V0 prefix688 affineA affineB)
open Q27WindowPopulation (index stride cutoff indexBook windowDescent)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048

private theorem prefixB (u : Nat) : oddCount (Y (index u)) 867 = 688 := by
  have book : B (parameter u) = B 134338 + (81 * 2 ^ 867) * u := indexBook u
  have product : 27 * ((81 * 2 ^ 867) * u) = 2 ^ 867 * (3 ^ 7 * u) := by
    calc
      _ = 2 ^ 867 * ((27 * 81) * u) := by ac_rfl
      _ = _ := rfl
  have input : Y (index u) = Y (B 134338) + 2 ^ 867 * (3 ^ 7 * u) := by
    change Y (B (parameter u)) = _
    rw [book]
    unfold Y
    rw [Nat.mul_add, product]
    ac_rfl
  rw [input]
  exact (cylinder (Y (B 134338)) 867 (3 ^ 7 * u)).2.1.trans prefix688

private theorem oddsWithEvenTail {z p R h : Nat} (fits : p + R ≤ h)
    (tail : oddCount (orbit z p) R = 0) :
    oddCount z h ≤ oddCount z p + (h - (p + R)) := by
  have split := oddCount_add z (p + R) (h - (p + R))
  rw [Nat.add_sub_of_le fits, oddCount_add z p R, tail, Nat.add_zero] at split
  rw [split]
  exact Nat.add_le_add_left (Mer494.odds _ _) _

private theorem failFirst {x h : Nat} (large : 32 ≤ h) (few : 4 * oddCount x h ≤ h) :
    Mer494.bad (Mer498.margin (Mer501.n h)) h x = true ∧ Mer501.f h x = true := by
  let M := Mer498.margin (Mer501.n h)
  have margin : 64 ≤ M := Mer498.margin_ge _
  have many : 3 * h ≤ 4 * (h - oddCount x h) := by omega
  have coefficient : 4 * (M + 2) < 3 * (2 * M) := by omega
  have scaled : 4 * ((M + 2) * h) < 4 * (2 * M * (h - oddCount x h)) := by
    calc
      _ = (4 * (M + 2)) * h := by ac_rfl
      _ < (3 * (2 * M)) * h := Nat.mul_lt_mul_of_pos_right coefficient (by omega)
      _ = (2 * M) * (3 * h) := by ac_rfl
      _ ≤ (2 * M) * (4 * (h - oddCount x h)) := Nat.mul_le_mul_left _ many
      _ = _ := by ac_rfl
  have strict : (M + 2) * h < 2 * M * (h - oddCount x h) := by omega
  have first : Mer494.bad (Mer498.margin (Mer501.n h)) h x = true := by
    unfold Mer494.bad Mer494.outside
    exact decide_eq_true (Or.inr strict)
  refine ⟨first, ?_⟩
  cases n : Mer501.n h with
  | zero =>
    have upper := Mer501.upper h
    rw [n] at upper
    norm_num at upper
    omega
  | succ d =>
    have bad : Mer494.bad (Mer498.margin (d + 1)) h x = true := by simpa only [n] using first
    simp only [Mer501.f, n, Mer498.blocks, Mer497.triple, Mer497.stage, bad, Bool.true_or]

private theorem indexComparison {a b p q c : Nat} (positive : 0 < p) (bpos : 2 ≤ b)
    (plow : p ≤ q) (qhigh : q ≤ 10 * p) (clow : c ≤ p)
    (book : p * (27 * a + 20) + c = q * (27 * b + 21)) : b ≤ a ∧ a < 16 * b := by
  have lo : p * (27 * b + 21) ≤ p * (27 * a + 21) := calc
    _ ≤ q * (27 * b + 21) := Nat.mul_le_mul_right _ plow
    _ = p * (27 * a + 20) + c := book.symm
    _ ≤ p * (27 * a + 20) + p := Nat.add_le_add_left clow _
    _ = p * (27 * a + 20) + p * 1 := by rw [Nat.mul_one]
    _ = p * (27 * a + 21) := (Nat.mul_add p (27 * a + 20) 1).symm
  have hi : p * (27 * a + 20) ≤ p * (10 * (27 * b + 21)) := calc
    _ ≤ p * (27 * a + 20) + c := Nat.le_add_right _ _
    _ = q * (27 * b + 21) := book
    _ ≤ (10 * p) * (27 * b + 21) := Nat.mul_le_mul_right _ qhigh
    _ = _ := by ac_rfl
  have low := Nat.le_of_mul_le_mul_left lo positive
  have high := Nat.le_of_mul_le_mul_left hi positive
  exact ⟨by omega, by omega⟩

private theorem compareAB (t : Nat) (bpos : 2 ≤ B t) : B t ≤ A t ∧ A t < 16 * B t := by
  let v := Power263.ap (Mer273.high t)
  have aBook : 2 ^ 164 * (27 * A t + 20) + 1 = 3 ^ 286 * (3 * Pivot259.w v) :=
    (Pivot259.yEquation v).1
  have bBook : 27 * B t + 21 = 2 ^ 286 * (3 * Pivot259.w v) := (Pivot259.yEquation v).2
  have book : 2 ^ 450 * (27 * A t + 20) + 2 ^ 286 = 3 ^ 286 * (27 * B t + 21) := calc
    _ = 2 ^ 286 * (2 ^ 164 * (27 * A t + 20) + 1) := by
      rw [Nat.mul_add (2 ^ 286 : Nat) (2 ^ 164 * (27 * A t + 20)) 1, Nat.mul_one,
        ← Nat.mul_assoc (2 ^ 286 : Nat) (2 ^ 164) (27 * A t + 20), ← Nat.pow_add]
    _ = 2 ^ 286 * (3 ^ 286 * (3 * Pivot259.w v)) := by rw [aBook]
    _ = 3 ^ 286 * (2 ^ 286 * (3 * Pivot259.w v)) := by ac_rfl
    _ = _ := by rw [← bBook]
  exact indexComparison (by decide +kernel) bpos (by decide +kernel) (by decide +kernel)
    (by decide +kernel) book

private theorem logIndex {b k : Nat} (floor : 2 ^ k ≤ b) (ceil : b < 2 ^ (k + 1)) :
    b.log2 = k := by
  have pos : 0 < b := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) floor
  have lo := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr floor
  have hi := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr ceil
  omega

private theorem logA (u k : Nat) (large : 2248 ≤ k) (floor : 2 ^ k ≤ index u)
    (ceil : index u < 2 ^ (k + 1)) :
    k ≤ (A (parameter u)).log2 ∧ (A (parameter u)).log2 ≤ k + 4 := by
  have base : (2 : Nat) ^ 1 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 1 ≤ k)
  obtain ⟨lower, upper⟩ := compareAB (parameter u) (Nat.le_trans base floor)
  have lo := Nat.le_trans floor lower
  have pos : 0 < A (parameter u) := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  have hi : A (parameter u) < 2 ^ (k + 5) := calc
    _ < 16 * index u := upper
    _ < 16 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left ceil (by decide)
    _ = 2 ^ (4 + (k + 1)) := (Nat.pow_add 2 4 (k + 1)).symm
    _ = _ := congrArg (fun e : Nat => (2 : Nat) ^ e) (by omega)
  have a := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr lo
  have b := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr hi
  exact ⟨a, by omega⟩

theorem defectsAt (u k L : Nat) (large : 2248 ≤ k) (enough : 1104 ≤ L)
    (scale : 8 * L ≤ k) (floor : 2 ^ k ≤ index u) (ceil : index u < 2 ^ (k + 1))
    (tail : oddCount (orbit (Y (A (parameter u))) 417) (k - L + 230) = 0) :
    oddCount (Y (index u)) k ≤ L - 409 ∧
    oddCount (Y (A (parameter u))) (A (parameter u)).log2 ≤ L - 226 ∧
    Mer494.bad (Mer498.margin (Mer501.n (index u).log2)) (index u).log2 (Y (index u)) = true ∧
    Mer494.bad (Mer498.margin (Mer501.n (A (parameter u)).log2)) (A (parameter u)).log2
      (Y (A (parameter u))) = true ∧
    Mer501.f (index u).log2 (Y (index u)) = true ∧
    Mer501.f (A (parameter u)).log2 (Y (A (parameter u))) = true := by
  let R := k - L + 230
  let h := (A (parameter u)).log2
  have clocks : R + L = k + 230 := by dsimp [R]; omega
  obtain ⟨lo, hi⟩ := logA u k large floor ceil
  change k ≤ h at lo
  change h ≤ k + 4 at hi
  have contact : orbit (Y (index u)) 867 = orbit (Y (A (parameter u))) 417 :=
    (affineB u).trans (affineA u).symm
  have evenB : oddCount (orbit (Y (index u)) 867) R = 0 := by
    rw [contact]
    exact tail
  have fitsB : 867 + R ≤ k := by omega
  have fitsA : 417 + R ≤ h := by omega
  have countB := oddsWithEvenTail fitsB evenB
  rw [prefixB u] at countB
  have countA := oddsWithEvenTail fitsA tail
  have initialA := Mer494.odds (Y (A (parameter u))) 417
  have lowB : oddCount (Y (index u)) k ≤ L - 409 := by omega
  have lowA : oddCount (Y (A (parameter u))) h ≤ L - 226 := by omega
  have failB := failFirst (x := Y (index u)) (h := k) (by omega) (by omega)
  have failA := failFirst (x := Y (A (parameter u))) (h := h) (by omega) (by omega)
  rw [logIndex floor ceil]
  exact ⟨lowB, lowA, failB.1, failA.1, failB.2, failA.2⟩

theorem windowDefects (k L N : Nat) (large : 2248 ≤ k) (enough : 1104 ≤ L)
    (scale : 8 * L ≤ k) (threshold : 2 ^ L ≤ N) :
    let K := 2 ^ (L - 1104)
    let R := k - L + 230
    ∃ pick : Fin K → Nat, Function.Injective pick ∧
      Function.Injective (fun j => index (pick j)) ∧ ∀ j,
      cutoff ≤ pick j ∧ 2 ^ k ≤ index (pick j) ∧ index (pick j) < 2 ^ (k + 1) ∧
      2 ^ R ∣ V0 + 3 ^ 695 * pick j ∧
      0 < orbit (Y (A (parameter (pick j)))) (417 + R) ∧
      orbit (Y (A (parameter (pick j)))) (417 + R) < N ∧
      oddCount (orbit (Y (A (parameter (pick j)))) 417) R = 0 ∧
      oddCount (Y (index (pick j))) k ≤ L - 409 ∧
      oddCount (Y (A (parameter (pick j)))) (A (parameter (pick j))).log2 ≤ L - 226 ∧
      Mer494.bad (Mer498.margin (Mer501.n (index (pick j)).log2)) (index (pick j)).log2
        (Y (index (pick j))) = true ∧
      Mer494.bad (Mer498.margin (Mer501.n (A (parameter (pick j))).log2)) (A (parameter (pick j))).log2
        (Y (A (parameter (pick j)))) = true ∧
      Mer501.f (index (pick j)).log2 (Y (index (pick j))) = true ∧
      Mer501.f (A (parameter (pick j))).log2 (Y (A (parameter (pick j)))) = true := by
  obtain ⟨pick, distinct, distinctB, selected⟩ := windowDescent k L N large enough (by omega) threshold
  refine ⟨pick, distinct, distinctB, ?_⟩
  intro j
  obtain ⟨cut, floor, ceil, divisible, positive, small, tail⟩ := selected j
  exact ⟨cut, floor, ceil, divisible, positive, small, tail,
    defectsAt (pick j) k L large enough scale floor ceil tail⟩

end Q27WindowDefects
