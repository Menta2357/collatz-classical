import TernaryBridge

namespace TernaryFamilies
open TernaryBridge Nexo701

-- Both base obligations are arguments, for any orbit-invariant C.
theorem transfer {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    {L u v : Nat} (hx : run L (X v) = 9*u+8) (hy : run L (Y v) = Y u)
    (pv : P C v) (base : C (X u) → C (9*u+8)) : P C u := by
  have along (k n : Nat) : C n ↔ C (run k n) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (stable _)
  intro h
  rw [← hy]
  apply (along _ _).mp
  apply pv
  apply (along _ _).mpr
  rw [hx]
  exact base h

theorem X11 (k : Nat) : run 11 (X (1888+2048*k)) = 9*(74+81*k)+8 ∧
    trace 11 (X (1888+2048*k)) = [0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (1888+2048*k)) = 5666+6144*k := by unfold run X; omega
  have p0 : (run 0 (X (1888+2048*k))) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (1888+2048*k)) = 2833+3072*k := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : (run 1 (X (1888+2048*k))) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (1888+2048*k)) = 4250+4608*k := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : (run 2 (X (1888+2048*k))) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (1888+2048*k)) = 2125+2304*k := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : (run 3 (X (1888+2048*k))) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (1888+2048*k)) = 3188+3456*k := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : (run 4 (X (1888+2048*k))) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (1888+2048*k)) = 1594+1728*k := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : (run 5 (X (1888+2048*k))) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (1888+2048*k)) = 797+864*k := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : (run 6 (X (1888+2048*k))) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (1888+2048*k)) = 1196+1296*k := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : (run 7 (X (1888+2048*k))) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (1888+2048*k)) = 598+648*k := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : (run 8 (X (1888+2048*k))) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (1888+2048*k)) = 299+324*k := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : (run 9 (X (1888+2048*k))) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (1888+2048*k)) = 449+486*k := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : (run 10 (X (1888+2048*k))) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (1888+2048*k)) = 674+729*k := by
    rw [run, h10]
    unfold F
    split <;> omega
  constructor
  · rw [h11]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] <;> rfl

theorem Y11 (k : Nat) : run 11 (Y (1888+2048*k)) = Y (74+81*k) ∧
    trace 11 (Y (1888+2048*k)) = [0,0,1,0,0,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (1888+2048*k)) = 50996+55296*k := by unfold run Y; omega
  have p0 : (run 0 (Y (1888+2048*k))) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (1888+2048*k)) = 25498+27648*k := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : (run 1 (Y (1888+2048*k))) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (1888+2048*k)) = 12749+13824*k := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : (run 2 (Y (1888+2048*k))) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (1888+2048*k)) = 19124+20736*k := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : (run 3 (Y (1888+2048*k))) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (1888+2048*k)) = 9562+10368*k := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : (run 4 (Y (1888+2048*k))) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (1888+2048*k)) = 4781+5184*k := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : (run 5 (Y (1888+2048*k))) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (1888+2048*k)) = 7172+7776*k := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : (run 6 (Y (1888+2048*k))) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (1888+2048*k)) = 3586+3888*k := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : (run 7 (Y (1888+2048*k))) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (1888+2048*k)) = 1793+1944*k := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : (run 8 (Y (1888+2048*k))) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (1888+2048*k)) = 2690+2916*k := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : (run 9 (Y (1888+2048*k))) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (1888+2048*k)) = 1345+1458*k := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : (run 10 (Y (1888+2048*k))) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (1888+2048*k)) = 2018+2187*k := by
    rw [run, h10]
    unfold F
    split <;> omega
  constructor
  · rw [h11]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] <;> rfl

theorem rank11 (k : Nat) : ((1888+2048*k+1)%3 ≠ 0 ↔ k%3 ≠ 2) ∧
    (k%3 ≠ 2 ↔ (74+81*k)%243 = 74 ∨ (74+81*k)%243 = 155) ∧
    (74+81*k+1)%3 = 0 := by omega

theorem X9 (k : Nat) : run 9 (X (187+512*k)) = 9*(29+81*k)+8 ∧
    trace 9 (X (187+512*k)) = [1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (187+512*k)) = 563+1536*k := by unfold run X; omega
  have p0 : (run 0 (X (187+512*k))) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (187+512*k)) = 845+2304*k := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : (run 1 (X (187+512*k))) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (187+512*k)) = 1268+3456*k := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : (run 2 (X (187+512*k))) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (187+512*k)) = 634+1728*k := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : (run 3 (X (187+512*k))) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (187+512*k)) = 317+864*k := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : (run 4 (X (187+512*k))) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (187+512*k)) = 476+1296*k := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : (run 5 (X (187+512*k))) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (187+512*k)) = 238+648*k := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : (run 6 (X (187+512*k))) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (187+512*k)) = 119+324*k := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : (run 7 (X (187+512*k))) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (187+512*k)) = 179+486*k := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : (run 8 (X (187+512*k))) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (187+512*k)) = 269+729*k := by
    rw [run, h8]
    unfold F
    split <;> omega
  constructor
  · rw [h9]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8] <;> rfl

theorem Y9 (k : Nat) : run 9 (Y (187+512*k)) = Y (29+81*k) ∧
    trace 9 (Y (187+512*k)) = [1,0,0,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (187+512*k)) = 5069+13824*k := by unfold run Y; omega
  have p0 : (run 0 (Y (187+512*k))) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (187+512*k)) = 7604+20736*k := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : (run 1 (Y (187+512*k))) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (187+512*k)) = 3802+10368*k := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : (run 2 (Y (187+512*k))) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (187+512*k)) = 1901+5184*k := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : (run 3 (Y (187+512*k))) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (187+512*k)) = 2852+7776*k := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : (run 4 (Y (187+512*k))) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (187+512*k)) = 1426+3888*k := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : (run 5 (Y (187+512*k))) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (187+512*k)) = 713+1944*k := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : (run 6 (Y (187+512*k))) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (187+512*k)) = 1070+2916*k := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : (run 7 (Y (187+512*k))) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (187+512*k)) = 535+1458*k := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : (run 8 (Y (187+512*k))) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (187+512*k)) = 803+2187*k := by
    rw [run, h8]
    unfold F
    split <;> omega
  constructor
  · rw [h9]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8] <;> rfl

theorem rank9 (k : Nat) : ((187+512*k+1)%3 ≠ 0 ↔ k%3 ≠ 2) ∧
    (k%3 ≠ 2 ↔ (29+81*k)%243 = 29 ∨ (29+81*k)%243 = 110) ∧
    (29+81*k+1)%3 = 0 := by omega
end TernaryFamilies
