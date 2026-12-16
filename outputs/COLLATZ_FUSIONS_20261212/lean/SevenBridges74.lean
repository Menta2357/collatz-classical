import TernaryFamilies

namespace SevenBridges74
open TernaryBridge Nexo701

def Bridge (u v L : Nat) (wx wy : List Nat) : Prop :=
  run L (X v) = 9*u+8 ∧ run L (Y v) = Y u ∧
  trace L (X v) = wx ∧ trace L (Y v) = wy ∧ ¬ 3 ∣ (v+1)

theorem conditional {u v L wx wy} (row : Bridge u v L wx wy)
    {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (pv : P C v) (base : C (X u) → C (9*u+8)) : P C u :=
  TernaryFamilies.transfer stable row.1 row.2.1 pv base

private theorem X236 (h : Nat) : run 13 (X (2659+24576*h)) = 9*(236+2187*h)+8 ∧ trace 13 (X (2659+24576*h)) = [1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (2659+24576*h)) = 7979+73728*h := by unfold run X; omega
  have p0 : run 0 (X (2659+24576*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (2659+24576*h)) = 11969+110592*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (2659+24576*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (2659+24576*h)) = 17954+165888*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (2659+24576*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (2659+24576*h)) = 8977+82944*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (2659+24576*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (2659+24576*h)) = 13466+124416*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (2659+24576*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (2659+24576*h)) = 6733+62208*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (2659+24576*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (2659+24576*h)) = 10100+93312*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (2659+24576*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (2659+24576*h)) = 5050+46656*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (2659+24576*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (2659+24576*h)) = 2525+23328*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (2659+24576*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (2659+24576*h)) = 3788+34992*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (2659+24576*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (2659+24576*h)) = 1894+17496*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (2659+24576*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (2659+24576*h)) = 947+8748*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (2659+24576*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (2659+24576*h)) = 1421+13122*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (2659+24576*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (2659+24576*h)) = 2132+19683*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  constructor
  · rw [h13]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12] <;> rfl

private theorem Y236 (h : Nat) : run 13 (Y (2659+24576*h)) = Y (236+2187*h) ∧ trace 13 (Y (2659+24576*h)) = [1,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (2659+24576*h)) = 71813+663552*h := by unfold run Y; omega
  have p0 : run 0 (Y (2659+24576*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (2659+24576*h)) = 107720+995328*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (2659+24576*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (2659+24576*h)) = 53860+497664*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (2659+24576*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (2659+24576*h)) = 26930+248832*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (2659+24576*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (2659+24576*h)) = 13465+124416*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (2659+24576*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (2659+24576*h)) = 20198+186624*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (2659+24576*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (2659+24576*h)) = 10099+93312*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (2659+24576*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (2659+24576*h)) = 15149+139968*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (2659+24576*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (2659+24576*h)) = 22724+209952*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (2659+24576*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (2659+24576*h)) = 11362+104976*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (2659+24576*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (2659+24576*h)) = 5681+52488*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (2659+24576*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (2659+24576*h)) = 8522+78732*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (2659+24576*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (2659+24576*h)) = 4261+39366*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (2659+24576*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (2659+24576*h)) = 6392+59049*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  constructor
  · rw [h13]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12] <;> rfl

-- X: OOEOEOEEOEEOO    Y: OEEEOEOOEEOEO
theorem row236 (h : Nat) : Bridge (236+2187*h) (2659+24576*h) 13
    [1,1,0,1,0,1,0,0,1,0,0,1,1] [1,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X236 h).1, (Y236 h).1, (X236 h).2, (Y236 h).2, by omega⟩

private theorem X479 (h : Nat) : run 14 (X (10780+49152*h)) = 9*(479+2187*h)+8 ∧ trace 14 (X (10780+49152*h)) = [0,1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (10780+49152*h)) = 32342+147456*h := by unfold run X; omega
  have p0 : run 0 (X (10780+49152*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (10780+49152*h)) = 16171+73728*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (10780+49152*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (10780+49152*h)) = 24257+110592*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (10780+49152*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (10780+49152*h)) = 36386+165888*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (10780+49152*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (10780+49152*h)) = 18193+82944*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (10780+49152*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (10780+49152*h)) = 27290+124416*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (10780+49152*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (10780+49152*h)) = 13645+62208*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (10780+49152*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (10780+49152*h)) = 20468+93312*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (10780+49152*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (10780+49152*h)) = 10234+46656*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (10780+49152*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (10780+49152*h)) = 5117+23328*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (10780+49152*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (10780+49152*h)) = 7676+34992*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (10780+49152*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (10780+49152*h)) = 3838+17496*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (10780+49152*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (10780+49152*h)) = 1919+8748*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (10780+49152*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (10780+49152*h)) = 2879+13122*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (10780+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (10780+49152*h)) = 4319+19683*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

private theorem Y479 (h : Nat) : run 14 (Y (10780+49152*h)) = Y (479+2187*h) ∧ trace 14 (Y (10780+49152*h)) = [0,0,0,1,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (10780+49152*h)) = 291080+1327104*h := by unfold run Y; omega
  have p0 : run 0 (Y (10780+49152*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (10780+49152*h)) = 145540+663552*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (10780+49152*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (10780+49152*h)) = 72770+331776*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (10780+49152*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (10780+49152*h)) = 36385+165888*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (10780+49152*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (10780+49152*h)) = 54578+248832*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (10780+49152*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (10780+49152*h)) = 27289+124416*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (10780+49152*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (10780+49152*h)) = 40934+186624*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (10780+49152*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (10780+49152*h)) = 20467+93312*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (10780+49152*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (10780+49152*h)) = 30701+139968*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (10780+49152*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (10780+49152*h)) = 46052+209952*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (10780+49152*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (10780+49152*h)) = 23026+104976*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (10780+49152*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (10780+49152*h)) = 11513+52488*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (10780+49152*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (10780+49152*h)) = 17270+78732*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (10780+49152*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (10780+49152*h)) = 8635+39366*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (10780+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (10780+49152*h)) = 12953+59049*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

-- X: EOOEOEOEEOEEOO    Y: EEEOEOEOOEEOEO
theorem row479 (h : Nat) : Bridge (479+2187*h) (10780+49152*h) 14
    [0,1,1,0,1,0,1,0,0,1,0,0,1,1] [0,0,0,1,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X479 h).1, (Y479 h).1, (X479 h).2, (Y479 h).2, by omega⟩

private theorem X965 (h : Nat) : run 13 (X (10851+24576*h)) = 9*(965+2187*h)+8 ∧ trace 13 (X (10851+24576*h)) = [1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (10851+24576*h)) = 32555+73728*h := by unfold run X; omega
  have p0 : run 0 (X (10851+24576*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (10851+24576*h)) = 48833+110592*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (10851+24576*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (10851+24576*h)) = 73250+165888*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (10851+24576*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (10851+24576*h)) = 36625+82944*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (10851+24576*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (10851+24576*h)) = 54938+124416*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (10851+24576*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (10851+24576*h)) = 27469+62208*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (10851+24576*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (10851+24576*h)) = 41204+93312*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (10851+24576*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (10851+24576*h)) = 20602+46656*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (10851+24576*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (10851+24576*h)) = 10301+23328*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (10851+24576*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (10851+24576*h)) = 15452+34992*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (10851+24576*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (10851+24576*h)) = 7726+17496*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (10851+24576*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (10851+24576*h)) = 3863+8748*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (10851+24576*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (10851+24576*h)) = 5795+13122*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (10851+24576*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (10851+24576*h)) = 8693+19683*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  constructor
  · rw [h13]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12] <;> rfl

private theorem Y965 (h : Nat) : run 13 (Y (10851+24576*h)) = Y (965+2187*h) ∧ trace 13 (Y (10851+24576*h)) = [1,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (10851+24576*h)) = 292997+663552*h := by unfold run Y; omega
  have p0 : run 0 (Y (10851+24576*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (10851+24576*h)) = 439496+995328*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (10851+24576*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (10851+24576*h)) = 219748+497664*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (10851+24576*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (10851+24576*h)) = 109874+248832*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (10851+24576*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (10851+24576*h)) = 54937+124416*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (10851+24576*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (10851+24576*h)) = 82406+186624*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (10851+24576*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (10851+24576*h)) = 41203+93312*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (10851+24576*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (10851+24576*h)) = 61805+139968*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (10851+24576*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (10851+24576*h)) = 92708+209952*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (10851+24576*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (10851+24576*h)) = 46354+104976*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (10851+24576*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (10851+24576*h)) = 23177+52488*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (10851+24576*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (10851+24576*h)) = 34766+78732*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (10851+24576*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (10851+24576*h)) = 17383+39366*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (10851+24576*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (10851+24576*h)) = 26075+59049*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  constructor
  · rw [h13]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12] <;> rfl

-- X: OOEOEOEEOEEOO    Y: OEEEOEOOEEOEO
theorem row965 (h : Nat) : Bridge (965+2187*h) (10851+24576*h) 13
    [1,1,0,1,0,1,0,0,1,0,0,1,1] [1,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X965 h).1, (Y965 h).1, (X965 h).2, (Y965 h).2, by omega⟩

private theorem X1208 (h : Nat) : run 16 (X (108658+196608*h)) = 9*(1208+2187*h)+8 ∧ trace 16 (X (108658+196608*h)) = [0,0,0,1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (108658+196608*h)) = 325976+589824*h := by unfold run X; omega
  have p0 : run 0 (X (108658+196608*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (108658+196608*h)) = 162988+294912*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (108658+196608*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (108658+196608*h)) = 81494+147456*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (108658+196608*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (108658+196608*h)) = 40747+73728*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (108658+196608*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (108658+196608*h)) = 61121+110592*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (108658+196608*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (108658+196608*h)) = 91682+165888*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (108658+196608*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (108658+196608*h)) = 45841+82944*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (108658+196608*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (108658+196608*h)) = 68762+124416*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (108658+196608*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (108658+196608*h)) = 34381+62208*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (108658+196608*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (108658+196608*h)) = 51572+93312*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (108658+196608*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (108658+196608*h)) = 25786+46656*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (108658+196608*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (108658+196608*h)) = 12893+23328*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (108658+196608*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (108658+196608*h)) = 19340+34992*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (108658+196608*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (108658+196608*h)) = 9670+17496*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (108658+196608*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (108658+196608*h)) = 4835+8748*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (108658+196608*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (X (108658+196608*h)) = 7253+13122*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (108658+196608*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (108658+196608*h)) = 10880+19683*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  constructor
  · rw [h16]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> rfl

private theorem Y1208 (h : Nat) : run 16 (Y (108658+196608*h)) = Y (1208+2187*h) ∧ trace 16 (Y (108658+196608*h)) = [0,1,0,0,1,0,0,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (108658+196608*h)) = 2933786+5308416*h := by unfold run Y; omega
  have p0 : run 0 (Y (108658+196608*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (108658+196608*h)) = 1466893+2654208*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (108658+196608*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (108658+196608*h)) = 2200340+3981312*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (108658+196608*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (108658+196608*h)) = 1100170+1990656*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (108658+196608*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (108658+196608*h)) = 550085+995328*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (108658+196608*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (108658+196608*h)) = 825128+1492992*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (108658+196608*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (108658+196608*h)) = 412564+746496*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (108658+196608*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (108658+196608*h)) = 206282+373248*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (108658+196608*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (108658+196608*h)) = 103141+186624*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (108658+196608*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (108658+196608*h)) = 154712+279936*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (108658+196608*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (108658+196608*h)) = 77356+139968*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (108658+196608*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (108658+196608*h)) = 38678+69984*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (108658+196608*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (108658+196608*h)) = 19339+34992*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (108658+196608*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (108658+196608*h)) = 29009+52488*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (108658+196608*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (108658+196608*h)) = 43514+78732*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (108658+196608*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (108658+196608*h)) = 21757+39366*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (108658+196608*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (108658+196608*h)) = 32636+59049*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  constructor
  · rw [h16]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> rfl

-- X: EEEOOEOEOEEOEEOO    Y: EOEEOEEEOEEEOOEO
theorem row1208 (h : Nat) : Bridge (1208+2187*h) (108658+196608*h) 16
    [0,0,0,1,1,0,1,0,1,0,0,1,0,0,1,1] [0,1,0,0,1,0,0,0,1,0,0,0,1,1,0,1] :=
  ⟨(X1208 h).1, (Y1208 h).1, (X1208 h).2, (Y1208 h).2, by omega⟩

private theorem X1451 (h : Nat) : run 18 (X (522018+786432*h)) = 9*(1451+2187*h)+8 ∧ trace 18 (X (522018+786432*h)) = [0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (522018+786432*h)) = 1566056+2359296*h := by unfold run X; omega
  have p0 : run 0 (X (522018+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (522018+786432*h)) = 783028+1179648*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (522018+786432*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (522018+786432*h)) = 391514+589824*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (522018+786432*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (522018+786432*h)) = 195757+294912*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (522018+786432*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (522018+786432*h)) = 293636+442368*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (522018+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (522018+786432*h)) = 146818+221184*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (522018+786432*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (522018+786432*h)) = 73409+110592*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (522018+786432*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (522018+786432*h)) = 110114+165888*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (522018+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (522018+786432*h)) = 55057+82944*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (522018+786432*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (522018+786432*h)) = 82586+124416*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (522018+786432*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (522018+786432*h)) = 41293+62208*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (522018+786432*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (522018+786432*h)) = 61940+93312*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (522018+786432*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (522018+786432*h)) = 30970+46656*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (522018+786432*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (522018+786432*h)) = 15485+23328*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (522018+786432*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (522018+786432*h)) = 23228+34992*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (522018+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (522018+786432*h)) = 11614+17496*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (522018+786432*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (522018+786432*h)) = 5807+8748*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (522018+786432*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (522018+786432*h)) = 8711+13122*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (522018+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (522018+786432*h)) = 13067+19683*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

private theorem Y1451 (h : Nat) : run 18 (Y (522018+786432*h)) = Y (1451+2187*h) ∧ trace 18 (Y (522018+786432*h)) = [0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (522018+786432*h)) = 14094506+21233664*h := by unfold run Y; omega
  have p0 : run 0 (Y (522018+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (522018+786432*h)) = 7047253+10616832*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (522018+786432*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (522018+786432*h)) = 10570880+15925248*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (522018+786432*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (522018+786432*h)) = 5285440+7962624*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (522018+786432*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (522018+786432*h)) = 2642720+3981312*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (522018+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (522018+786432*h)) = 1321360+1990656*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (522018+786432*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (522018+786432*h)) = 660680+995328*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (522018+786432*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (522018+786432*h)) = 330340+497664*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (522018+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (522018+786432*h)) = 165170+248832*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (522018+786432*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (522018+786432*h)) = 82585+124416*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (522018+786432*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (522018+786432*h)) = 123878+186624*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (522018+786432*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (522018+786432*h)) = 61939+93312*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (522018+786432*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (522018+786432*h)) = 92909+139968*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (522018+786432*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (522018+786432*h)) = 139364+209952*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (522018+786432*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (522018+786432*h)) = 69682+104976*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (522018+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (522018+786432*h)) = 34841+52488*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (522018+786432*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (522018+786432*h)) = 52262+78732*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (522018+786432*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (522018+786432*h)) = 26131+39366*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (522018+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (Y (522018+786432*h)) = 39197+59049*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

-- X: EEEOEEOEOEOEEOEEOO    Y: EOEEEEEEEOEOOEEOEO
theorem row1451 (h : Nat) : Bridge (1451+2187*h) (522018+786432*h) 18
    [0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] [0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X1451 h).1, (Y1451 h).1, (X1451 h).2, (Y1451 h).2, by omega⟩

private theorem X1937 (h : Nat) : run 14 (X (43548+49152*h)) = 9*(1937+2187*h)+8 ∧ trace 14 (X (43548+49152*h)) = [0,1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (43548+49152*h)) = 130646+147456*h := by unfold run X; omega
  have p0 : run 0 (X (43548+49152*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (43548+49152*h)) = 65323+73728*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (43548+49152*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (43548+49152*h)) = 97985+110592*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (43548+49152*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (43548+49152*h)) = 146978+165888*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (43548+49152*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (43548+49152*h)) = 73489+82944*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (43548+49152*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (43548+49152*h)) = 110234+124416*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (43548+49152*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (43548+49152*h)) = 55117+62208*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (43548+49152*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (43548+49152*h)) = 82676+93312*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (43548+49152*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (43548+49152*h)) = 41338+46656*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (43548+49152*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (43548+49152*h)) = 20669+23328*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (43548+49152*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (43548+49152*h)) = 31004+34992*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (43548+49152*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (43548+49152*h)) = 15502+17496*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (43548+49152*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (43548+49152*h)) = 7751+8748*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (43548+49152*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (43548+49152*h)) = 11627+13122*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (43548+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (43548+49152*h)) = 17441+19683*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

private theorem Y1937 (h : Nat) : run 14 (Y (43548+49152*h)) = Y (1937+2187*h) ∧ trace 14 (Y (43548+49152*h)) = [0,0,0,1,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (43548+49152*h)) = 1175816+1327104*h := by unfold run Y; omega
  have p0 : run 0 (Y (43548+49152*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (43548+49152*h)) = 587908+663552*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (43548+49152*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (43548+49152*h)) = 293954+331776*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (43548+49152*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (43548+49152*h)) = 146977+165888*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (43548+49152*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (43548+49152*h)) = 220466+248832*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (43548+49152*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (43548+49152*h)) = 110233+124416*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (43548+49152*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (43548+49152*h)) = 165350+186624*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (43548+49152*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (43548+49152*h)) = 82675+93312*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (43548+49152*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (43548+49152*h)) = 124013+139968*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (43548+49152*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (43548+49152*h)) = 186020+209952*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (43548+49152*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (43548+49152*h)) = 93010+104976*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (43548+49152*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (43548+49152*h)) = 46505+52488*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (43548+49152*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (43548+49152*h)) = 69758+78732*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (43548+49152*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (43548+49152*h)) = 34879+39366*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (43548+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (43548+49152*h)) = 52319+59049*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

-- X: EOOEOEOEEOEEOO    Y: EEEOEOEOOEEOEO
theorem row1937 (h : Nat) : Bridge (1937+2187*h) (43548+49152*h) 14
    [0,1,1,0,1,0,1,0,0,1,0,0,1,1] [0,0,0,1,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X1937 h).1, (Y1937 h).1, (X1937 h).2, (Y1937 h).2, by omega⟩

private theorem X2180 (h : Nat) : run 18 (X (784162+786432*h)) = 9*(2180+2187*h)+8 ∧ trace 18 (X (784162+786432*h)) = [0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (784162+786432*h)) = 2352488+2359296*h := by unfold run X; omega
  have p0 : run 0 (X (784162+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (784162+786432*h)) = 1176244+1179648*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (784162+786432*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (784162+786432*h)) = 588122+589824*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (784162+786432*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (784162+786432*h)) = 294061+294912*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (784162+786432*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (784162+786432*h)) = 441092+442368*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (784162+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (784162+786432*h)) = 220546+221184*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (784162+786432*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (784162+786432*h)) = 110273+110592*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (784162+786432*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (784162+786432*h)) = 165410+165888*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (784162+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (784162+786432*h)) = 82705+82944*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (784162+786432*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (784162+786432*h)) = 124058+124416*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (784162+786432*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (784162+786432*h)) = 62029+62208*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (784162+786432*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (784162+786432*h)) = 93044+93312*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (784162+786432*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (784162+786432*h)) = 46522+46656*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (784162+786432*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (784162+786432*h)) = 23261+23328*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (784162+786432*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (784162+786432*h)) = 34892+34992*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (784162+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (784162+786432*h)) = 17446+17496*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (784162+786432*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (784162+786432*h)) = 8723+8748*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (784162+786432*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (784162+786432*h)) = 13085+13122*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (784162+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (784162+786432*h)) = 19628+19683*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

private theorem Y2180 (h : Nat) : run 18 (Y (784162+786432*h)) = Y (2180+2187*h) ∧ trace 18 (Y (784162+786432*h)) = [0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (784162+786432*h)) = 21172394+21233664*h := by unfold run Y; omega
  have p0 : run 0 (Y (784162+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (784162+786432*h)) = 10586197+10616832*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (784162+786432*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (784162+786432*h)) = 15879296+15925248*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (784162+786432*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (784162+786432*h)) = 7939648+7962624*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (784162+786432*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (784162+786432*h)) = 3969824+3981312*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (784162+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (784162+786432*h)) = 1984912+1990656*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (784162+786432*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (784162+786432*h)) = 992456+995328*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (784162+786432*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (784162+786432*h)) = 496228+497664*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (784162+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (784162+786432*h)) = 248114+248832*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (784162+786432*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (784162+786432*h)) = 124057+124416*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (784162+786432*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (784162+786432*h)) = 186086+186624*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (784162+786432*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (784162+786432*h)) = 93043+93312*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (784162+786432*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (784162+786432*h)) = 139565+139968*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (784162+786432*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (784162+786432*h)) = 209348+209952*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (784162+786432*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (784162+786432*h)) = 104674+104976*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (784162+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (784162+786432*h)) = 52337+52488*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (784162+786432*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (784162+786432*h)) = 78506+78732*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (784162+786432*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (784162+786432*h)) = 39253+39366*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (784162+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (Y (784162+786432*h)) = 58880+59049*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

-- X: EEEOEEOEOEOEEOEEOO    Y: EOEEEEEEEOEOOEEOEO
theorem row2180 (h : Nat) : Bridge (2180+2187*h) (784162+786432*h) 18
    [0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] [0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X2180 h).1, (Y2180 h).1, (X2180 h).2, (Y2180 h).2, by omega⟩

def Covered (u : Nat) : Prop :=
  u%243 = 74 ∨ u%243 = 155 ∨ u%2187 = 236 ∨ u%2187 = 479 ∨ u%2187 = 965 ∨ u%2187 = 1208 ∨ u%2187 = 1451 ∨ u%2187 = 1937 ∨ u%2187 = 2180

theorem coverage (u : Nat) (branch : u%81 = 74) :
    ¬ Covered u ↔ u%2187 = 722 ∨ u%2187 = 1694 := by
  have ha : u%2187%81 = u%81 := Nat.mod_mod_of_dvd _ (by decide)
  have hb : u%2187%243 = u%243 := Nat.mod_mod_of_dvd _ (by decide)
  have bound := Nat.mod_lt u (by decide : 0 < 2187)
  unfold Covered
  rw [← hb]
  omega
end SevenBridges74
