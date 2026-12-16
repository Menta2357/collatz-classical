import Base65H0

namespace Base65H0
open Nexo701 TernaryBridge

-- OO
private theorem seedX (t : Nat) : run 2 (X (seed t)) = 1451519+71663616*t := by
  have h0 : run 0 (X (seed t)) = 645119+31850496*t := by unfold run X seed Base65Nexo.seed; omega
  have h1 : run 1 (X (seed t)) = 967679+47775744*t := by
    change F (run 0 (X (seed t))) = _
    rw [h0]
    unfold F
    split <;> omega
  change F (run 1 (X (seed t))) = _
  rw [h1]
  unfold F
  split <;> omega

-- EEEEEOEEEE
private theorem shiftX (t : Nat) : run 10 (X (Base65Odd.shifted (seed t))) = 1451519+71663616*t := by
  have h0 : run 0 (X (Base65Odd.shifted (seed t))) = 495451808+24461180928*t := by unfold run X Base65Odd.shifted seed Base65Nexo.seed; omega
  have h1 : run 1 (X (Base65Odd.shifted (seed t))) = 247725904+12230590464*t := by
    change F (run 0 (X (Base65Odd.shifted (seed t)))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (X (Base65Odd.shifted (seed t))) = 123862952+6115295232*t := by
    change F (run 1 (X (Base65Odd.shifted (seed t)))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (X (Base65Odd.shifted (seed t))) = 61931476+3057647616*t := by
    change F (run 2 (X (Base65Odd.shifted (seed t)))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (X (Base65Odd.shifted (seed t))) = 30965738+1528823808*t := by
    change F (run 3 (X (Base65Odd.shifted (seed t)))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (X (Base65Odd.shifted (seed t))) = 15482869+764411904*t := by
    change F (run 4 (X (Base65Odd.shifted (seed t)))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (X (Base65Odd.shifted (seed t))) = 23224304+1146617856*t := by
    change F (run 5 (X (Base65Odd.shifted (seed t)))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (X (Base65Odd.shifted (seed t))) = 11612152+573308928*t := by
    change F (run 6 (X (Base65Odd.shifted (seed t)))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (X (Base65Odd.shifted (seed t))) = 5806076+286654464*t := by
    change F (run 7 (X (Base65Odd.shifted (seed t)))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (X (Base65Odd.shifted (seed t))) = 2903038+143327232*t := by
    change F (run 8 (X (Base65Odd.shifted (seed t)))) = _
    rw [h8]
    unfold F
    split <;> omega
  change F (run 9 (X (Base65Odd.shifted (seed t)))) = _
  rw [h9]
  unfold F
  split <;> omega

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (stable _)

theorem base65_guarded {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base : ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w) (t : Nat)
    (guard : Guard (L t)) : P C (seed t) := by
  have us : Base65Odd.shifted (seed t)=50570+62208*(seed t/81) := by
    unfold Base65Odd.shifted seed Base65Nexo.seed
    omega
  have ps : P C (Base65Odd.shifted (seed t)) := by rw [us]; exact Base65Odd.anchor stable base _
  intro cx
  have cs := (along stable 2 _).mp cx
  rw [seedX, ← shiftX] at cs
  exact (historical_books t guard).transfer stable (ps ((along stable 10 _).mpr cs))

theorem base65_class64 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base : ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w) (p : Nat) :
    P C (21448703+679477248*p) := by
  have hs : 21448703+679477248*p=seed (2+64*p) := by unfold seed Base65Nexo.seed; omega
  rw [hs]
  exact base65_guarded stable base _ (class64_guard p)

end Base65H0
