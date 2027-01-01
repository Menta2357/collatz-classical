import SevenBridges74
namespace ElevenBridges29
open Nexo701 SevenBridges74 TernaryBridge

private theorem X677 (h : Nat) : run 25 (X (31192618+100663296*h)) = 9*(677+2187*h)+8 ∧ trace 25 (X (31192618+100663296*h)) = [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (31192618+100663296*h)) = 93577856+301989888*h := by unfold run X; omega
  have p0 : run 0 (X (31192618+100663296*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (31192618+100663296*h)) = 46788928+150994944*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (31192618+100663296*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (31192618+100663296*h)) = 23394464+75497472*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (31192618+100663296*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (31192618+100663296*h)) = 11697232+37748736*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (31192618+100663296*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (31192618+100663296*h)) = 5848616+18874368*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (31192618+100663296*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (31192618+100663296*h)) = 2924308+9437184*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (31192618+100663296*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (31192618+100663296*h)) = 1462154+4718592*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (31192618+100663296*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (31192618+100663296*h)) = 731077+2359296*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (31192618+100663296*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (31192618+100663296*h)) = 1096616+3538944*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (31192618+100663296*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (31192618+100663296*h)) = 548308+1769472*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (31192618+100663296*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (31192618+100663296*h)) = 274154+884736*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (31192618+100663296*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (31192618+100663296*h)) = 137077+442368*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (31192618+100663296*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (31192618+100663296*h)) = 205616+663552*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (31192618+100663296*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (31192618+100663296*h)) = 102808+331776*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (31192618+100663296*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (31192618+100663296*h)) = 51404+165888*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (31192618+100663296*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (31192618+100663296*h)) = 25702+82944*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (31192618+100663296*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (31192618+100663296*h)) = 12851+41472*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (31192618+100663296*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (31192618+100663296*h)) = 19277+62208*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (31192618+100663296*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (31192618+100663296*h)) = 28916+93312*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (31192618+100663296*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (31192618+100663296*h)) = 14458+46656*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (31192618+100663296*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (31192618+100663296*h)) = 7229+23328*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (31192618+100663296*h)) % 2 = 1 := by rw [h20]; omega
  have h21 : run 21 (X (31192618+100663296*h)) = 10844+34992*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (31192618+100663296*h)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (X (31192618+100663296*h)) = 5422+17496*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (X (31192618+100663296*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (X (31192618+100663296*h)) = 2711+8748*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (X (31192618+100663296*h)) % 2 = 1 := by rw [h23]; omega
  have h24 : run 24 (X (31192618+100663296*h)) = 4067+13122*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (X (31192618+100663296*h)) % 2 = 1 := by rw [h24]; omega
  have h25 : run 25 (X (31192618+100663296*h)) = 6101+19683*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  constructor
  · rw [h25]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24] <;> rfl

private theorem Y677 (h : Nat) : run 25 (Y (31192618+100663296*h)) = Y (677+2187*h) ∧ trace 25 (Y (31192618+100663296*h)) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (31192618+100663296*h)) = 842200706+2717908992*h := by unfold run Y; omega
  have p0 : run 0 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (31192618+100663296*h)) = 421100353+1358954496*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (31192618+100663296*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (31192618+100663296*h)) = 631650530+2038431744*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (31192618+100663296*h)) = 315825265+1019215872*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (31192618+100663296*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (31192618+100663296*h)) = 473737898+1528823808*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (31192618+100663296*h)) = 236868949+764411904*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (31192618+100663296*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (31192618+100663296*h)) = 355303424+1146617856*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (31192618+100663296*h)) = 177651712+573308928*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (31192618+100663296*h)) = 88825856+286654464*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (31192618+100663296*h)) = 44412928+143327232*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (31192618+100663296*h)) = 22206464+71663616*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (31192618+100663296*h)) = 11103232+35831808*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (31192618+100663296*h)) = 5551616+17915904*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (31192618+100663296*h)) = 2775808+8957952*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (31192618+100663296*h)) = 1387904+4478976*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (31192618+100663296*h)) = 693952+2239488*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (31192618+100663296*h)) = 346976+1119744*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (31192618+100663296*h)) = 173488+559872*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (31192618+100663296*h)) = 86744+279936*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (31192618+100663296*h)) = 43372+139968*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (Y (31192618+100663296*h)) = 21686+69984*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (31192618+100663296*h)) = 10843+34992*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (31192618+100663296*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (Y (31192618+100663296*h)) = 16265+52488*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (Y (31192618+100663296*h)) % 2 = 1 := by rw [h22]; omega
  have h23 : run 23 (Y (31192618+100663296*h)) = 24398+78732*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (Y (31192618+100663296*h)) % 2 = 0 := by rw [h23]; omega
  have h24 : run 24 (Y (31192618+100663296*h)) = 12199+39366*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (Y (31192618+100663296*h)) % 2 = 1 := by rw [h24]; omega
  have h25 : run 25 (Y (31192618+100663296*h)) = 18299+59049*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  constructor
  · rw [h25]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24] <;> rfl

-- X: EEEEEEEOEEEOEEEEOOEEOEEOO    Y: EOEOEOEEEEEEEEEEEEEEEOOEO
theorem row677 (h : Nat) : Bridge (677+2187*h) (31192618+100663296*h) 25
    [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X677 h).1, (Y677 h).1, (X677 h).2, (Y677 h).2, by omega⟩

private theorem X1406 (h : Nat) : run 25 (X (64747050+100663296*h)) = 9*(1406+2187*h)+8 ∧ trace 25 (X (64747050+100663296*h)) = [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (64747050+100663296*h)) = 194241152+301989888*h := by unfold run X; omega
  have p0 : run 0 (X (64747050+100663296*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (64747050+100663296*h)) = 97120576+150994944*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (64747050+100663296*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (64747050+100663296*h)) = 48560288+75497472*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (64747050+100663296*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (64747050+100663296*h)) = 24280144+37748736*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (64747050+100663296*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (64747050+100663296*h)) = 12140072+18874368*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (64747050+100663296*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (64747050+100663296*h)) = 6070036+9437184*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (64747050+100663296*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (64747050+100663296*h)) = 3035018+4718592*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (64747050+100663296*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (64747050+100663296*h)) = 1517509+2359296*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (64747050+100663296*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (64747050+100663296*h)) = 2276264+3538944*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (64747050+100663296*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (64747050+100663296*h)) = 1138132+1769472*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (64747050+100663296*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (64747050+100663296*h)) = 569066+884736*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (64747050+100663296*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (64747050+100663296*h)) = 284533+442368*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (64747050+100663296*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (64747050+100663296*h)) = 426800+663552*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (64747050+100663296*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (64747050+100663296*h)) = 213400+331776*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (64747050+100663296*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (64747050+100663296*h)) = 106700+165888*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (64747050+100663296*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (64747050+100663296*h)) = 53350+82944*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (64747050+100663296*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (64747050+100663296*h)) = 26675+41472*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (64747050+100663296*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (64747050+100663296*h)) = 40013+62208*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (64747050+100663296*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (64747050+100663296*h)) = 60020+93312*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (64747050+100663296*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (64747050+100663296*h)) = 30010+46656*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (64747050+100663296*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (64747050+100663296*h)) = 15005+23328*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (64747050+100663296*h)) % 2 = 1 := by rw [h20]; omega
  have h21 : run 21 (X (64747050+100663296*h)) = 22508+34992*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (64747050+100663296*h)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (X (64747050+100663296*h)) = 11254+17496*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (X (64747050+100663296*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (X (64747050+100663296*h)) = 5627+8748*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (X (64747050+100663296*h)) % 2 = 1 := by rw [h23]; omega
  have h24 : run 24 (X (64747050+100663296*h)) = 8441+13122*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (X (64747050+100663296*h)) % 2 = 1 := by rw [h24]; omega
  have h25 : run 25 (X (64747050+100663296*h)) = 12662+19683*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  constructor
  · rw [h25]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24] <;> rfl

private theorem Y1406 (h : Nat) : run 25 (Y (64747050+100663296*h)) = Y (1406+2187*h) ∧ trace 25 (Y (64747050+100663296*h)) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (64747050+100663296*h)) = 1748170370+2717908992*h := by unfold run Y; omega
  have p0 : run 0 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (64747050+100663296*h)) = 874085185+1358954496*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (64747050+100663296*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (64747050+100663296*h)) = 1311127778+2038431744*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (64747050+100663296*h)) = 655563889+1019215872*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (64747050+100663296*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (64747050+100663296*h)) = 983345834+1528823808*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (64747050+100663296*h)) = 491672917+764411904*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (64747050+100663296*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (64747050+100663296*h)) = 737509376+1146617856*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (64747050+100663296*h)) = 368754688+573308928*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (64747050+100663296*h)) = 184377344+286654464*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (64747050+100663296*h)) = 92188672+143327232*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (64747050+100663296*h)) = 46094336+71663616*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (64747050+100663296*h)) = 23047168+35831808*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (64747050+100663296*h)) = 11523584+17915904*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (64747050+100663296*h)) = 5761792+8957952*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (64747050+100663296*h)) = 2880896+4478976*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (64747050+100663296*h)) = 1440448+2239488*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (64747050+100663296*h)) = 720224+1119744*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (64747050+100663296*h)) = 360112+559872*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (64747050+100663296*h)) = 180056+279936*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (64747050+100663296*h)) = 90028+139968*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (Y (64747050+100663296*h)) = 45014+69984*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (64747050+100663296*h)) = 22507+34992*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (64747050+100663296*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (Y (64747050+100663296*h)) = 33761+52488*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (Y (64747050+100663296*h)) % 2 = 1 := by rw [h22]; omega
  have h23 : run 23 (Y (64747050+100663296*h)) = 50642+78732*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (Y (64747050+100663296*h)) % 2 = 0 := by rw [h23]; omega
  have h24 : run 24 (Y (64747050+100663296*h)) = 25321+39366*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (Y (64747050+100663296*h)) % 2 = 1 := by rw [h24]; omega
  have h25 : run 25 (Y (64747050+100663296*h)) = 37982+59049*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  constructor
  · rw [h25]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24] <;> rfl

-- X: EEEEEEEOEEEOEEEEOOEEOEEOO    Y: EOEOEOEEEEEEEEEEEEEEEOOEO
theorem row1406 (h : Nat) : Bridge (1406+2187*h) (64747050+100663296*h) 25
    [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X1406 h).1, (Y1406 h).1, (X1406 h).2, (Y1406 h).2, by omega⟩

private theorem X2135 (h : Nat) : run 20 (X (1023973+3145728*h)) = 9*(2135+6561*h)+8 ∧ trace 20 (X (1023973+3145728*h)) = [1,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (1023973+3145728*h)) = 3071921+9437184*h := by unfold run X; omega
  have p0 : run 0 (X (1023973+3145728*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (1023973+3145728*h)) = 4607882+14155776*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (1023973+3145728*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (1023973+3145728*h)) = 2303941+7077888*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (1023973+3145728*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (1023973+3145728*h)) = 3455912+10616832*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (1023973+3145728*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (1023973+3145728*h)) = 1727956+5308416*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (1023973+3145728*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (1023973+3145728*h)) = 863978+2654208*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (1023973+3145728*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (1023973+3145728*h)) = 431989+1327104*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (1023973+3145728*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (1023973+3145728*h)) = 647984+1990656*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (1023973+3145728*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (1023973+3145728*h)) = 323992+995328*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (1023973+3145728*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (1023973+3145728*h)) = 161996+497664*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (1023973+3145728*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (1023973+3145728*h)) = 80998+248832*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (1023973+3145728*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (1023973+3145728*h)) = 40499+124416*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (1023973+3145728*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (1023973+3145728*h)) = 60749+186624*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (1023973+3145728*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (1023973+3145728*h)) = 91124+279936*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (1023973+3145728*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (1023973+3145728*h)) = 45562+139968*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (1023973+3145728*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (1023973+3145728*h)) = 22781+69984*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (1023973+3145728*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (1023973+3145728*h)) = 34172+104976*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (1023973+3145728*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (X (1023973+3145728*h)) = 17086+52488*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (1023973+3145728*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (X (1023973+3145728*h)) = 8543+26244*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (1023973+3145728*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (X (1023973+3145728*h)) = 12815+39366*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (1023973+3145728*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (X (1023973+3145728*h)) = 19223+59049*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  constructor
  · rw [h20]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19] <;> rfl

private theorem Y2135 (h : Nat) : run 20 (Y (1023973+3145728*h)) = Y (2135+6561*h) ∧ trace 20 (Y (1023973+3145728*h)) = [1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (1023973+3145728*h)) = 27647291+84934656*h := by unfold run Y; omega
  have p0 : run 0 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (1023973+3145728*h)) = 41470937+127401984*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (1023973+3145728*h)) = 62206406+191102976*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (1023973+3145728*h)) = 31103203+95551488*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (1023973+3145728*h)) = 46654805+143327232*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (1023973+3145728*h)) = 69982208+214990848*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (1023973+3145728*h)) = 34991104+107495424*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (1023973+3145728*h)) = 17495552+53747712*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (1023973+3145728*h)) = 8747776+26873856*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (1023973+3145728*h)) = 4373888+13436928*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (1023973+3145728*h)) = 2186944+6718464*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (1023973+3145728*h)) = 1093472+3359232*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (1023973+3145728*h)) = 546736+1679616*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (1023973+3145728*h)) = 273368+839808*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (1023973+3145728*h)) = 136684+419904*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (1023973+3145728*h)) = 68342+209952*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (1023973+3145728*h)) = 34171+104976*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (Y (1023973+3145728*h)) = 51257+157464*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (Y (1023973+3145728*h)) = 76886+236196*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (1023973+3145728*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (1023973+3145728*h)) = 38443+118098*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (1023973+3145728*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (1023973+3145728*h)) = 57665+177147*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  constructor
  · rw [h20]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19] <;> rfl

-- X: OEOEEEOEEEEOOEEOEEOO    Y: OOEOOEEEEEEEEEEEOOEO
theorem row2135 (h : Nat) : Bridge (2135+6561*h) (1023973+3145728*h) 20
    [1,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X2135 h).1, (Y2135 h).1, (X2135 h).2, (Y2135 h).2, by omega⟩

private theorem X6509 (h : Nat) : run 20 (X (3121125+3145728*h)) = 9*(6509+6561*h)+8 ∧ trace 20 (X (3121125+3145728*h)) = [1,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (3121125+3145728*h)) = 9363377+9437184*h := by unfold run X; omega
  have p0 : run 0 (X (3121125+3145728*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (3121125+3145728*h)) = 14045066+14155776*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (3121125+3145728*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (3121125+3145728*h)) = 7022533+7077888*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (3121125+3145728*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (3121125+3145728*h)) = 10533800+10616832*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (3121125+3145728*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (3121125+3145728*h)) = 5266900+5308416*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (3121125+3145728*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (3121125+3145728*h)) = 2633450+2654208*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (3121125+3145728*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (3121125+3145728*h)) = 1316725+1327104*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (3121125+3145728*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (3121125+3145728*h)) = 1975088+1990656*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (3121125+3145728*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (3121125+3145728*h)) = 987544+995328*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (3121125+3145728*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (3121125+3145728*h)) = 493772+497664*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (3121125+3145728*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (3121125+3145728*h)) = 246886+248832*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (3121125+3145728*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (3121125+3145728*h)) = 123443+124416*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (3121125+3145728*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (3121125+3145728*h)) = 185165+186624*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (3121125+3145728*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (3121125+3145728*h)) = 277748+279936*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (3121125+3145728*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (3121125+3145728*h)) = 138874+139968*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (3121125+3145728*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (3121125+3145728*h)) = 69437+69984*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (3121125+3145728*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (3121125+3145728*h)) = 104156+104976*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (3121125+3145728*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (X (3121125+3145728*h)) = 52078+52488*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (3121125+3145728*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (X (3121125+3145728*h)) = 26039+26244*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (3121125+3145728*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (X (3121125+3145728*h)) = 39059+39366*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (3121125+3145728*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (X (3121125+3145728*h)) = 58589+59049*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  constructor
  · rw [h20]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19] <;> rfl

private theorem Y6509 (h : Nat) : run 20 (Y (3121125+3145728*h)) = Y (6509+6561*h) ∧ trace 20 (Y (3121125+3145728*h)) = [1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (3121125+3145728*h)) = 84270395+84934656*h := by unfold run Y; omega
  have p0 : run 0 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (3121125+3145728*h)) = 126405593+127401984*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (3121125+3145728*h)) = 189608390+191102976*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (3121125+3145728*h)) = 94804195+95551488*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (3121125+3145728*h)) = 142206293+143327232*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (3121125+3145728*h)) = 213309440+214990848*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (3121125+3145728*h)) = 106654720+107495424*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (3121125+3145728*h)) = 53327360+53747712*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (3121125+3145728*h)) = 26663680+26873856*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (3121125+3145728*h)) = 13331840+13436928*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (3121125+3145728*h)) = 6665920+6718464*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (3121125+3145728*h)) = 3332960+3359232*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (3121125+3145728*h)) = 1666480+1679616*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (3121125+3145728*h)) = 833240+839808*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (3121125+3145728*h)) = 416620+419904*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (3121125+3145728*h)) = 208310+209952*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (3121125+3145728*h)) = 104155+104976*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (Y (3121125+3145728*h)) = 156233+157464*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (Y (3121125+3145728*h)) = 234350+236196*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (3121125+3145728*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (3121125+3145728*h)) = 117175+118098*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (3121125+3145728*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (3121125+3145728*h)) = 175763+177147*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  constructor
  · rw [h20]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19] <;> rfl

-- X: OEOEEEOEEEEOOEEOEEOO    Y: OOEOOEEEEEEEEEEEOOEO
theorem row6509 (h : Nat) : Bridge (6509+6561*h) (3121125+3145728*h) 20
    [1,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X6509 h).1, (Y6509 h).1, (X6509 h).2, (Y6509 h).2, by omega⟩

private theorem X4322 (h : Nat) : run 35 (X (22637770282+103079215104*h)) = 9*(4322+19683*h)+8 ∧ trace 35 (X (22637770282+103079215104*h)) = [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (22637770282+103079215104*h)) = 67913310848+309237645312*h := by unfold run X; omega
  have p0 : run 0 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (22637770282+103079215104*h)) = 33956655424+154618822656*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (22637770282+103079215104*h)) = 16978327712+77309411328*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (22637770282+103079215104*h)) = 8489163856+38654705664*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (22637770282+103079215104*h)) = 4244581928+19327352832*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (22637770282+103079215104*h)) = 2122290964+9663676416*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (22637770282+103079215104*h)) = 1061145482+4831838208*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (22637770282+103079215104*h)) = 530572741+2415919104*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (22637770282+103079215104*h)) = 795859112+3623878656*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (22637770282+103079215104*h)) = 397929556+1811939328*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (22637770282+103079215104*h)) = 198964778+905969664*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (22637770282+103079215104*h)) = 99482389+452984832*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (22637770282+103079215104*h)) = 149223584+679477248*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (22637770282+103079215104*h)) = 74611792+339738624*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (22637770282+103079215104*h)) = 37305896+169869312*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (22637770282+103079215104*h)) = 18652948+84934656*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (22637770282+103079215104*h)) = 9326474+42467328*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (X (22637770282+103079215104*h)) = 4663237+21233664*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (22637770282+103079215104*h)) = 6994856+31850496*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (22637770282+103079215104*h)) = 3497428+15925248*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (22637770282+103079215104*h)) = 1748714+7962624*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (X (22637770282+103079215104*h)) = 874357+3981312*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (X (22637770282+103079215104*h)) = 1311536+5971968*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (X (22637770282+103079215104*h)) = 655768+2985984*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h23]; omega
  have h24 : run 24 (X (22637770282+103079215104*h)) = 327884+1492992*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h24]; omega
  have h25 : run 25 (X (22637770282+103079215104*h)) = 163942+746496*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  have p25 : run 25 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h25]; omega
  have h26 : run 26 (X (22637770282+103079215104*h)) = 81971+373248*h := by
    rw [run, h25]
    unfold F
    split <;> omega
  have p26 : run 26 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h26]; omega
  have h27 : run 27 (X (22637770282+103079215104*h)) = 122957+559872*h := by
    rw [run, h26]
    unfold F
    split <;> omega
  have p27 : run 27 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h27]; omega
  have h28 : run 28 (X (22637770282+103079215104*h)) = 184436+839808*h := by
    rw [run, h27]
    unfold F
    split <;> omega
  have p28 : run 28 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h28]; omega
  have h29 : run 29 (X (22637770282+103079215104*h)) = 92218+419904*h := by
    rw [run, h28]
    unfold F
    split <;> omega
  have p29 : run 29 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h29]; omega
  have h30 : run 30 (X (22637770282+103079215104*h)) = 46109+209952*h := by
    rw [run, h29]
    unfold F
    split <;> omega
  have p30 : run 30 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h30]; omega
  have h31 : run 31 (X (22637770282+103079215104*h)) = 69164+314928*h := by
    rw [run, h30]
    unfold F
    split <;> omega
  have p31 : run 31 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h31]; omega
  have h32 : run 32 (X (22637770282+103079215104*h)) = 34582+157464*h := by
    rw [run, h31]
    unfold F
    split <;> omega
  have p32 : run 32 (X (22637770282+103079215104*h)) % 2 = 0 := by rw [h32]; omega
  have h33 : run 33 (X (22637770282+103079215104*h)) = 17291+78732*h := by
    rw [run, h32]
    unfold F
    split <;> omega
  have p33 : run 33 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h33]; omega
  have h34 : run 34 (X (22637770282+103079215104*h)) = 25937+118098*h := by
    rw [run, h33]
    unfold F
    split <;> omega
  have p34 : run 34 (X (22637770282+103079215104*h)) % 2 = 1 := by rw [h34]; omega
  have h35 : run 35 (X (22637770282+103079215104*h)) = 38906+177147*h := by
    rw [run, h34]
    unfold F
    split <;> omega
  constructor
  · rw [h35]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34] <;> rfl

private theorem Y4322 (h : Nat) : run 35 (Y (22637770282+103079215104*h)) = Y (4322+19683*h) ∧ trace 35 (Y (22637770282+103079215104*h)) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (22637770282+103079215104*h)) = 611219797634+2783138807808*h := by unfold run Y; omega
  have p0 : run 0 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (22637770282+103079215104*h)) = 305609898817+1391569403904*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (22637770282+103079215104*h)) = 458414848226+2087354105856*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (22637770282+103079215104*h)) = 229207424113+1043677052928*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (22637770282+103079215104*h)) = 343811136170+1565515579392*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (22637770282+103079215104*h)) = 171905568085+782757789696*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (22637770282+103079215104*h)) = 257858352128+1174136684544*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (22637770282+103079215104*h)) = 128929176064+587068342272*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (22637770282+103079215104*h)) = 64464588032+293534171136*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (22637770282+103079215104*h)) = 32232294016+146767085568*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (22637770282+103079215104*h)) = 16116147008+73383542784*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (22637770282+103079215104*h)) = 8058073504+36691771392*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (22637770282+103079215104*h)) = 4029036752+18345885696*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (22637770282+103079215104*h)) = 2014518376+9172942848*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (22637770282+103079215104*h)) = 1007259188+4586471424*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (22637770282+103079215104*h)) = 503629594+2293235712*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (22637770282+103079215104*h)) = 251814797+1146617856*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (Y (22637770282+103079215104*h)) = 377722196+1719926784*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (22637770282+103079215104*h)) = 188861098+859963392*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (22637770282+103079215104*h)) = 94430549+429981696*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (22637770282+103079215104*h)) = 141645824+644972544*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (22637770282+103079215104*h)) = 70822912+322486272*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (Y (22637770282+103079215104*h)) = 35411456+161243136*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (Y (22637770282+103079215104*h)) = 17705728+80621568*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h23]; omega
  have h24 : run 24 (Y (22637770282+103079215104*h)) = 8852864+40310784*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h24]; omega
  have h25 : run 25 (Y (22637770282+103079215104*h)) = 4426432+20155392*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  have p25 : run 25 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h25]; omega
  have h26 : run 26 (Y (22637770282+103079215104*h)) = 2213216+10077696*h := by
    rw [run, h25]
    unfold F
    split <;> omega
  have p26 : run 26 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h26]; omega
  have h27 : run 27 (Y (22637770282+103079215104*h)) = 1106608+5038848*h := by
    rw [run, h26]
    unfold F
    split <;> omega
  have p27 : run 27 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h27]; omega
  have h28 : run 28 (Y (22637770282+103079215104*h)) = 553304+2519424*h := by
    rw [run, h27]
    unfold F
    split <;> omega
  have p28 : run 28 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h28]; omega
  have h29 : run 29 (Y (22637770282+103079215104*h)) = 276652+1259712*h := by
    rw [run, h28]
    unfold F
    split <;> omega
  have p29 : run 29 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h29]; omega
  have h30 : run 30 (Y (22637770282+103079215104*h)) = 138326+629856*h := by
    rw [run, h29]
    unfold F
    split <;> omega
  have p30 : run 30 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h30]; omega
  have h31 : run 31 (Y (22637770282+103079215104*h)) = 69163+314928*h := by
    rw [run, h30]
    unfold F
    split <;> omega
  have p31 : run 31 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h31]; omega
  have h32 : run 32 (Y (22637770282+103079215104*h)) = 103745+472392*h := by
    rw [run, h31]
    unfold F
    split <;> omega
  have p32 : run 32 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h32]; omega
  have h33 : run 33 (Y (22637770282+103079215104*h)) = 155618+708588*h := by
    rw [run, h32]
    unfold F
    split <;> omega
  have p33 : run 33 (Y (22637770282+103079215104*h)) % 2 = 0 := by rw [h33]; omega
  have h34 : run 34 (Y (22637770282+103079215104*h)) = 77809+354294*h := by
    rw [run, h33]
    unfold F
    split <;> omega
  have p34 : run 34 (Y (22637770282+103079215104*h)) % 2 = 1 := by rw [h34]; omega
  have h35 : run 35 (Y (22637770282+103079215104*h)) = 116714+531441*h := by
    rw [run, h34]
    unfold F
    split <;> omega
  constructor
  · rw [h35]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34] <;> rfl

-- X: EEEEEEEOEEEOEEEEEOEEEOEEEEOOEEOEEOO    Y: EOEOEOEEEEEEEEEEOEEOEEEEEEEEEEEOOEO
theorem row4322 (h : Nat) : Bridge (4322+19683*h) (22637770282+103079215104*h) 35
    [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X4322 h).1, (Y4322 h).1, (X4322 h).2, (Y4322 h).2, by omega⟩

private theorem X10883 (h : Nat) : run 35 (X (56997508650+103079215104*h)) = 9*(10883+19683*h)+8 ∧ trace 35 (X (56997508650+103079215104*h)) = [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (56997508650+103079215104*h)) = 170992525952+309237645312*h := by unfold run X; omega
  have p0 : run 0 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (56997508650+103079215104*h)) = 85496262976+154618822656*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (56997508650+103079215104*h)) = 42748131488+77309411328*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (56997508650+103079215104*h)) = 21374065744+38654705664*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (56997508650+103079215104*h)) = 10687032872+19327352832*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (56997508650+103079215104*h)) = 5343516436+9663676416*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (56997508650+103079215104*h)) = 2671758218+4831838208*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (56997508650+103079215104*h)) = 1335879109+2415919104*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (56997508650+103079215104*h)) = 2003818664+3623878656*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (56997508650+103079215104*h)) = 1001909332+1811939328*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (56997508650+103079215104*h)) = 500954666+905969664*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (56997508650+103079215104*h)) = 250477333+452984832*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (56997508650+103079215104*h)) = 375716000+679477248*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (56997508650+103079215104*h)) = 187858000+339738624*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (56997508650+103079215104*h)) = 93929000+169869312*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (56997508650+103079215104*h)) = 46964500+84934656*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (56997508650+103079215104*h)) = 23482250+42467328*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (X (56997508650+103079215104*h)) = 11741125+21233664*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (56997508650+103079215104*h)) = 17611688+31850496*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (56997508650+103079215104*h)) = 8805844+15925248*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (56997508650+103079215104*h)) = 4402922+7962624*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (X (56997508650+103079215104*h)) = 2201461+3981312*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (X (56997508650+103079215104*h)) = 3302192+5971968*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (X (56997508650+103079215104*h)) = 1651096+2985984*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h23]; omega
  have h24 : run 24 (X (56997508650+103079215104*h)) = 825548+1492992*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h24]; omega
  have h25 : run 25 (X (56997508650+103079215104*h)) = 412774+746496*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  have p25 : run 25 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h25]; omega
  have h26 : run 26 (X (56997508650+103079215104*h)) = 206387+373248*h := by
    rw [run, h25]
    unfold F
    split <;> omega
  have p26 : run 26 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h26]; omega
  have h27 : run 27 (X (56997508650+103079215104*h)) = 309581+559872*h := by
    rw [run, h26]
    unfold F
    split <;> omega
  have p27 : run 27 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h27]; omega
  have h28 : run 28 (X (56997508650+103079215104*h)) = 464372+839808*h := by
    rw [run, h27]
    unfold F
    split <;> omega
  have p28 : run 28 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h28]; omega
  have h29 : run 29 (X (56997508650+103079215104*h)) = 232186+419904*h := by
    rw [run, h28]
    unfold F
    split <;> omega
  have p29 : run 29 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h29]; omega
  have h30 : run 30 (X (56997508650+103079215104*h)) = 116093+209952*h := by
    rw [run, h29]
    unfold F
    split <;> omega
  have p30 : run 30 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h30]; omega
  have h31 : run 31 (X (56997508650+103079215104*h)) = 174140+314928*h := by
    rw [run, h30]
    unfold F
    split <;> omega
  have p31 : run 31 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h31]; omega
  have h32 : run 32 (X (56997508650+103079215104*h)) = 87070+157464*h := by
    rw [run, h31]
    unfold F
    split <;> omega
  have p32 : run 32 (X (56997508650+103079215104*h)) % 2 = 0 := by rw [h32]; omega
  have h33 : run 33 (X (56997508650+103079215104*h)) = 43535+78732*h := by
    rw [run, h32]
    unfold F
    split <;> omega
  have p33 : run 33 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h33]; omega
  have h34 : run 34 (X (56997508650+103079215104*h)) = 65303+118098*h := by
    rw [run, h33]
    unfold F
    split <;> omega
  have p34 : run 34 (X (56997508650+103079215104*h)) % 2 = 1 := by rw [h34]; omega
  have h35 : run 35 (X (56997508650+103079215104*h)) = 97955+177147*h := by
    rw [run, h34]
    unfold F
    split <;> omega
  constructor
  · rw [h35]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34] <;> rfl

private theorem Y10883 (h : Nat) : run 35 (Y (56997508650+103079215104*h)) = Y (10883+19683*h) ∧ trace 35 (Y (56997508650+103079215104*h)) = [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (56997508650+103079215104*h)) = 1538932733570+2783138807808*h := by unfold run Y; omega
  have p0 : run 0 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (56997508650+103079215104*h)) = 769466366785+1391569403904*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (56997508650+103079215104*h)) = 1154199550178+2087354105856*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (56997508650+103079215104*h)) = 577099775089+1043677052928*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (56997508650+103079215104*h)) = 865649662634+1565515579392*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (56997508650+103079215104*h)) = 432824831317+782757789696*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (56997508650+103079215104*h)) = 649237246976+1174136684544*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (56997508650+103079215104*h)) = 324618623488+587068342272*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (56997508650+103079215104*h)) = 162309311744+293534171136*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (56997508650+103079215104*h)) = 81154655872+146767085568*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (56997508650+103079215104*h)) = 40577327936+73383542784*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (56997508650+103079215104*h)) = 20288663968+36691771392*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (56997508650+103079215104*h)) = 10144331984+18345885696*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (56997508650+103079215104*h)) = 5072165992+9172942848*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (56997508650+103079215104*h)) = 2536082996+4586471424*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (56997508650+103079215104*h)) = 1268041498+2293235712*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (56997508650+103079215104*h)) = 634020749+1146617856*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (Y (56997508650+103079215104*h)) = 951031124+1719926784*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (56997508650+103079215104*h)) = 475515562+859963392*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (56997508650+103079215104*h)) = 237757781+429981696*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (56997508650+103079215104*h)) = 356636672+644972544*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (56997508650+103079215104*h)) = 178318336+322486272*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (Y (56997508650+103079215104*h)) = 89159168+161243136*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (Y (56997508650+103079215104*h)) = 44579584+80621568*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h23]; omega
  have h24 : run 24 (Y (56997508650+103079215104*h)) = 22289792+40310784*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  have p24 : run 24 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h24]; omega
  have h25 : run 25 (Y (56997508650+103079215104*h)) = 11144896+20155392*h := by
    rw [run, h24]
    unfold F
    split <;> omega
  have p25 : run 25 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h25]; omega
  have h26 : run 26 (Y (56997508650+103079215104*h)) = 5572448+10077696*h := by
    rw [run, h25]
    unfold F
    split <;> omega
  have p26 : run 26 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h26]; omega
  have h27 : run 27 (Y (56997508650+103079215104*h)) = 2786224+5038848*h := by
    rw [run, h26]
    unfold F
    split <;> omega
  have p27 : run 27 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h27]; omega
  have h28 : run 28 (Y (56997508650+103079215104*h)) = 1393112+2519424*h := by
    rw [run, h27]
    unfold F
    split <;> omega
  have p28 : run 28 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h28]; omega
  have h29 : run 29 (Y (56997508650+103079215104*h)) = 696556+1259712*h := by
    rw [run, h28]
    unfold F
    split <;> omega
  have p29 : run 29 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h29]; omega
  have h30 : run 30 (Y (56997508650+103079215104*h)) = 348278+629856*h := by
    rw [run, h29]
    unfold F
    split <;> omega
  have p30 : run 30 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h30]; omega
  have h31 : run 31 (Y (56997508650+103079215104*h)) = 174139+314928*h := by
    rw [run, h30]
    unfold F
    split <;> omega
  have p31 : run 31 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h31]; omega
  have h32 : run 32 (Y (56997508650+103079215104*h)) = 261209+472392*h := by
    rw [run, h31]
    unfold F
    split <;> omega
  have p32 : run 32 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h32]; omega
  have h33 : run 33 (Y (56997508650+103079215104*h)) = 391814+708588*h := by
    rw [run, h32]
    unfold F
    split <;> omega
  have p33 : run 33 (Y (56997508650+103079215104*h)) % 2 = 0 := by rw [h33]; omega
  have h34 : run 34 (Y (56997508650+103079215104*h)) = 195907+354294*h := by
    rw [run, h33]
    unfold F
    split <;> omega
  have p34 : run 34 (Y (56997508650+103079215104*h)) % 2 = 1 := by rw [h34]; omega
  have h35 : run 35 (Y (56997508650+103079215104*h)) = 293861+531441*h := by
    rw [run, h34]
    unfold F
    split <;> omega
  constructor
  · rw [h35]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34] <;> rfl

-- X: EEEEEEEOEEEOEEEEEOEEEOEEEEOOEEOEEOO    Y: EOEOEOEEEEEEEEEEOEEOEEEEEEEEEEEOOEO
theorem row10883 (h : Nat) : Bridge (10883+19683*h) (56997508650+103079215104*h) 35
    [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X10883 h).1, (Y10883 h).1, (X10883 h).2, (Y10883 h).2, by omega⟩

private theorem X17444 (h : Nat) : run 22 (X (3717331+12582912*h)) = 9*(17444+59049*h)+8 ∧ trace 22 (X (3717331+12582912*h)) = [1,1,0,1,1,0,1,0,0,0,1,0,0,0,0,0,1,1,0,0,1,1] := by
  have h0 : run 0 (X (3717331+12582912*h)) = 11151995+37748736*h := by unfold run X; omega
  have p0 : run 0 (X (3717331+12582912*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (3717331+12582912*h)) = 16727993+56623104*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (3717331+12582912*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (3717331+12582912*h)) = 25091990+84934656*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (3717331+12582912*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (3717331+12582912*h)) = 12545995+42467328*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (3717331+12582912*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (3717331+12582912*h)) = 18818993+63700992*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (3717331+12582912*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (3717331+12582912*h)) = 28228490+95551488*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (3717331+12582912*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (3717331+12582912*h)) = 14114245+47775744*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (3717331+12582912*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (3717331+12582912*h)) = 21171368+71663616*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (3717331+12582912*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (3717331+12582912*h)) = 10585684+35831808*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (3717331+12582912*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (3717331+12582912*h)) = 5292842+17915904*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (3717331+12582912*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (3717331+12582912*h)) = 2646421+8957952*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (3717331+12582912*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (3717331+12582912*h)) = 3969632+13436928*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (3717331+12582912*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (3717331+12582912*h)) = 1984816+6718464*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (3717331+12582912*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (3717331+12582912*h)) = 992408+3359232*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (3717331+12582912*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (3717331+12582912*h)) = 496204+1679616*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (3717331+12582912*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (3717331+12582912*h)) = 248102+839808*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (3717331+12582912*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (3717331+12582912*h)) = 124051+419904*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (3717331+12582912*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (3717331+12582912*h)) = 186077+629856*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (3717331+12582912*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (3717331+12582912*h)) = 279116+944784*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (3717331+12582912*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (3717331+12582912*h)) = 139558+472392*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (3717331+12582912*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (3717331+12582912*h)) = 69779+236196*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (3717331+12582912*h)) % 2 = 1 := by rw [h20]; omega
  have h21 : run 21 (X (3717331+12582912*h)) = 104669+354294*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (3717331+12582912*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (X (3717331+12582912*h)) = 157004+531441*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  constructor
  · rw [h22]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21] <;> rfl

private theorem Y17444 (h : Nat) : run 22 (Y (3717331+12582912*h)) = Y (17444+59049*h) ∧ trace 22 (Y (3717331+12582912*h)) = [1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (3717331+12582912*h)) = 100367957+339738624*h := by unfold run Y; omega
  have p0 : run 0 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (3717331+12582912*h)) = 150551936+509607936*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (3717331+12582912*h)) = 75275968+254803968*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (3717331+12582912*h)) = 37637984+127401984*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (3717331+12582912*h)) = 18818992+63700992*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (3717331+12582912*h)) = 9409496+31850496*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (3717331+12582912*h)) = 4704748+15925248*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (3717331+12582912*h)) = 2352374+7962624*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (3717331+12582912*h)) = 1176187+3981312*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (3717331+12582912*h)) = 1764281+5971968*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (3717331+12582912*h)) = 2646422+8957952*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (3717331+12582912*h)) = 1323211+4478976*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (3717331+12582912*h)) = 1984817+6718464*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (3717331+12582912*h)) = 2977226+10077696*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (3717331+12582912*h)) = 1488613+5038848*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (Y (3717331+12582912*h)) = 2232920+7558272*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (3717331+12582912*h)) = 1116460+3779136*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (3717331+12582912*h)) = 558230+1889568*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (3717331+12582912*h)) = 279115+944784*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (Y (3717331+12582912*h)) = 418673+1417176*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (3717331+12582912*h)) = 628010+2125764*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (3717331+12582912*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (3717331+12582912*h)) = 314005+1062882*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (3717331+12582912*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (Y (3717331+12582912*h)) = 471008+1594323*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  constructor
  · rw [h22]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21] <;> rfl

-- X: OOEOOEOEEEOEEEEEOOEEOO    Y: OEEEEEEEOOEOOEOEEEOOEO
theorem row17444 (h : Nat) : Bridge (17444+59049*h) (3717331+12582912*h) 22
    [1,1,0,1,1,0,1,0,0,0,1,0,0,0,0,0,1,1,0,0,1,1] [1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,0,0,0,1,1,0,1] :=
  ⟨(X17444 h).1, (Y17444 h).1, (X17444 h).2, (Y17444 h).2, by omega⟩

private theorem X56810 (h : Nat) : run 22 (X (12105939+12582912*h)) = 9*(56810+59049*h)+8 ∧ trace 22 (X (12105939+12582912*h)) = [1,1,0,1,1,0,1,0,0,0,1,0,0,0,0,0,1,1,0,0,1,1] := by
  have h0 : run 0 (X (12105939+12582912*h)) = 36317819+37748736*h := by unfold run X; omega
  have p0 : run 0 (X (12105939+12582912*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (12105939+12582912*h)) = 54476729+56623104*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (12105939+12582912*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (12105939+12582912*h)) = 81715094+84934656*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (12105939+12582912*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (12105939+12582912*h)) = 40857547+42467328*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (12105939+12582912*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (12105939+12582912*h)) = 61286321+63700992*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (12105939+12582912*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (12105939+12582912*h)) = 91929482+95551488*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (12105939+12582912*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (12105939+12582912*h)) = 45964741+47775744*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (12105939+12582912*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (12105939+12582912*h)) = 68947112+71663616*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (12105939+12582912*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (12105939+12582912*h)) = 34473556+35831808*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (12105939+12582912*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (12105939+12582912*h)) = 17236778+17915904*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (12105939+12582912*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (12105939+12582912*h)) = 8618389+8957952*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (12105939+12582912*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (12105939+12582912*h)) = 12927584+13436928*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (12105939+12582912*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (12105939+12582912*h)) = 6463792+6718464*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (12105939+12582912*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (12105939+12582912*h)) = 3231896+3359232*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (12105939+12582912*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (12105939+12582912*h)) = 1615948+1679616*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (12105939+12582912*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (12105939+12582912*h)) = 807974+839808*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (12105939+12582912*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (12105939+12582912*h)) = 403987+419904*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (12105939+12582912*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (12105939+12582912*h)) = 605981+629856*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (12105939+12582912*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (12105939+12582912*h)) = 908972+944784*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (12105939+12582912*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (12105939+12582912*h)) = 454486+472392*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (12105939+12582912*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (12105939+12582912*h)) = 227243+236196*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (12105939+12582912*h)) % 2 = 1 := by rw [h20]; omega
  have h21 : run 21 (X (12105939+12582912*h)) = 340865+354294*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (12105939+12582912*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (X (12105939+12582912*h)) = 511298+531441*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  constructor
  · rw [h22]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21] <;> rfl

private theorem Y56810 (h : Nat) : run 22 (Y (12105939+12582912*h)) = Y (56810+59049*h) ∧ trace 22 (Y (12105939+12582912*h)) = [1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (12105939+12582912*h)) = 326860373+339738624*h := by unfold run Y; omega
  have p0 : run 0 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (12105939+12582912*h)) = 490290560+509607936*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (12105939+12582912*h)) = 245145280+254803968*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (12105939+12582912*h)) = 122572640+127401984*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (12105939+12582912*h)) = 61286320+63700992*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (12105939+12582912*h)) = 30643160+31850496*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (12105939+12582912*h)) = 15321580+15925248*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (12105939+12582912*h)) = 7660790+7962624*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (12105939+12582912*h)) = 3830395+3981312*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (12105939+12582912*h)) = 5745593+5971968*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (12105939+12582912*h)) = 8618390+8957952*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (12105939+12582912*h)) = 4309195+4478976*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (12105939+12582912*h)) = 6463793+6718464*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (12105939+12582912*h)) = 9695690+10077696*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (12105939+12582912*h)) = 4847845+5038848*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (Y (12105939+12582912*h)) = 7271768+7558272*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (12105939+12582912*h)) = 3635884+3779136*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (12105939+12582912*h)) = 1817942+1889568*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (12105939+12582912*h)) = 908971+944784*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (Y (12105939+12582912*h)) = 1363457+1417176*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (12105939+12582912*h)) = 2045186+2125764*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (12105939+12582912*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (12105939+12582912*h)) = 1022593+1062882*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (12105939+12582912*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (Y (12105939+12582912*h)) = 1533890+1594323*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  constructor
  · rw [h22]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21] <;> rfl

-- X: OOEOOEOEEEOEEEEEOOEEOO    Y: OEEEEEEEOOEOOEOEEEOOEO
theorem row56810 (h : Nat) : Bridge (56810+59049*h) (12105939+12582912*h) 22
    [1,1,0,1,1,0,1,0,0,0,1,0,0,0,0,0,1,1,0,0,1,1] [1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,0,0,0,1,1,0,1] :=
  ⟨(X56810 h).1, (Y56810 h).1, (X56810 h).2, (Y56810 h).2, by omega⟩

private theorem X37127 (h : Nat) : run 23 (X (15823279+25165824*h)) = 9*(37127+59049*h)+8 ∧ trace 23 (X (15823279+25165824*h)) = [1,1,1,1,0,0,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (15823279+25165824*h)) = 47469839+75497472*h := by unfold run X; omega
  have p0 : run 0 (X (15823279+25165824*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (15823279+25165824*h)) = 71204759+113246208*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (15823279+25165824*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (15823279+25165824*h)) = 106807139+169869312*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (15823279+25165824*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (15823279+25165824*h)) = 160210709+254803968*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (15823279+25165824*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (15823279+25165824*h)) = 240316064+382205952*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (15823279+25165824*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (15823279+25165824*h)) = 120158032+191102976*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (15823279+25165824*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (15823279+25165824*h)) = 60079016+95551488*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (15823279+25165824*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (15823279+25165824*h)) = 30039508+47775744*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (15823279+25165824*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (15823279+25165824*h)) = 15019754+23887872*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (15823279+25165824*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (15823279+25165824*h)) = 7509877+11943936*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (15823279+25165824*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (15823279+25165824*h)) = 11264816+17915904*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (15823279+25165824*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (15823279+25165824*h)) = 5632408+8957952*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (15823279+25165824*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (15823279+25165824*h)) = 2816204+4478976*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (15823279+25165824*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (15823279+25165824*h)) = 1408102+2239488*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (15823279+25165824*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (15823279+25165824*h)) = 704051+1119744*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (15823279+25165824*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (X (15823279+25165824*h)) = 1056077+1679616*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (15823279+25165824*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (15823279+25165824*h)) = 1584116+2519424*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (15823279+25165824*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (X (15823279+25165824*h)) = 792058+1259712*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (15823279+25165824*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (X (15823279+25165824*h)) = 396029+629856*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (15823279+25165824*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (X (15823279+25165824*h)) = 594044+944784*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (15823279+25165824*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (X (15823279+25165824*h)) = 297022+472392*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (15823279+25165824*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (X (15823279+25165824*h)) = 148511+236196*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (15823279+25165824*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (X (15823279+25165824*h)) = 222767+354294*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (X (15823279+25165824*h)) % 2 = 1 := by rw [h22]; omega
  have h23 : run 23 (X (15823279+25165824*h)) = 334151+531441*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  constructor
  · rw [h23]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22] <;> rfl

private theorem Y37127 (h : Nat) : run 23 (Y (15823279+25165824*h)) = Y (37127+59049*h) ∧ trace 23 (Y (15823279+25165824*h)) = [1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (15823279+25165824*h)) = 427228553+679477248*h := by unfold run Y; omega
  have p0 : run 0 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (15823279+25165824*h)) = 640842830+1019215872*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (15823279+25165824*h)) = 320421415+509607936*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (15823279+25165824*h)) = 480632123+764411904*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (15823279+25165824*h)) = 720948185+1146617856*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (15823279+25165824*h)) = 1081422278+1719926784*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (15823279+25165824*h)) = 540711139+859963392*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (15823279+25165824*h)) = 811066709+1289945088*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (15823279+25165824*h)) = 1216600064+1934917632*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (15823279+25165824*h)) = 608300032+967458816*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (15823279+25165824*h)) = 304150016+483729408*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (15823279+25165824*h)) = 152075008+241864704*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (15823279+25165824*h)) = 76037504+120932352*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (15823279+25165824*h)) = 38018752+60466176*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (15823279+25165824*h)) = 19009376+30233088*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (15823279+25165824*h)) = 9504688+15116544*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (15823279+25165824*h)) = 4752344+7558272*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (15823279+25165824*h)) = 2376172+3779136*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (15823279+25165824*h)) = 1188086+1889568*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (15823279+25165824*h)) = 594043+944784*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (15823279+25165824*h)) = 891065+1417176*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h20]; omega
  have h21 : run 21 (Y (15823279+25165824*h)) = 1336598+2125764*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (15823279+25165824*h)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (Y (15823279+25165824*h)) = 668299+1062882*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (Y (15823279+25165824*h)) % 2 = 1 := by rw [h22]; omega
  have h23 : run 23 (Y (15823279+25165824*h)) = 1002449+1594323*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  constructor
  · rw [h23]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22] <;> rfl

-- X: OOOOEEEEEOEEEEOOEEOEEOO    Y: OEOOOEOOEEEEEEEEEEEOOEO
theorem row37127 (h : Nat) : Bridge (37127+59049*h) (15823279+25165824*h) 23
    [1,1,1,1,0,0,0,0,0,1,0,0,0,0,1,1,0,0,1,0,0,1,1] [1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1] :=
  ⟨(X37127 h).1, (Y37127 h).1, (X37127 h).2, (Y37127 h).2, by omega⟩

private theorem X191 (h : Nat) : run 10 (X (807+3072*h)) = 9*(191+729*h)+8 ∧ trace 10 (X (807+3072*h)) = [1,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (807+3072*h)) = 2423+9216*h := by unfold run X; omega
  have p0 : run 0 (X (807+3072*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (807+3072*h)) = 3635+13824*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (807+3072*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (807+3072*h)) = 5453+20736*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (807+3072*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (807+3072*h)) = 8180+31104*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (807+3072*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (807+3072*h)) = 4090+15552*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (807+3072*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (807+3072*h)) = 2045+7776*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (807+3072*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (807+3072*h)) = 3068+11664*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (807+3072*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (807+3072*h)) = 1534+5832*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (807+3072*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (807+3072*h)) = 767+2916*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (807+3072*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (807+3072*h)) = 1151+4374*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (807+3072*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (807+3072*h)) = 1727+6561*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  constructor
  · rw [h10]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] <;> rfl

private theorem Y191 (h : Nat) : run 10 (Y (807+3072*h)) = Y (191+729*h) ∧ trace 10 (Y (807+3072*h)) = [1,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (807+3072*h)) = 21809+82944*h := by unfold run Y; omega
  have p0 : run 0 (Y (807+3072*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (807+3072*h)) = 32714+124416*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (807+3072*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (807+3072*h)) = 16357+62208*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (807+3072*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (807+3072*h)) = 24536+93312*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (807+3072*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (807+3072*h)) = 12268+46656*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (807+3072*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (807+3072*h)) = 6134+23328*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (807+3072*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (807+3072*h)) = 3067+11664*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (807+3072*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (807+3072*h)) = 4601+17496*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (807+3072*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (807+3072*h)) = 6902+26244*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (807+3072*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (807+3072*h)) = 3451+13122*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (807+3072*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (807+3072*h)) = 5177+19683*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  constructor
  · rw [h10]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] <;> rfl

-- X: OOOEEOEEOO    Y: OEOEEEOOEO
theorem row191 (h : Nat) : Bridge (191+729*h) (807+3072*h) 10
    [1,1,1,0,0,1,0,0,1,1] [1,0,1,0,0,0,1,1,0,1] :=
  ⟨(X191 h).1, (Y191 h).1, (X191 h).2, (Y191 h).2, by omega⟩

private theorem X434 (h : Nat) : run 10 (X (1831+3072*h)) = 9*(434+729*h)+8 ∧ trace 10 (X (1831+3072*h)) = [1,1,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (1831+3072*h)) = 5495+9216*h := by unfold run X; omega
  have p0 : run 0 (X (1831+3072*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (1831+3072*h)) = 8243+13824*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (1831+3072*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (1831+3072*h)) = 12365+20736*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (1831+3072*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (1831+3072*h)) = 18548+31104*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (1831+3072*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (1831+3072*h)) = 9274+15552*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (1831+3072*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (1831+3072*h)) = 4637+7776*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (1831+3072*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (1831+3072*h)) = 6956+11664*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (1831+3072*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (1831+3072*h)) = 3478+5832*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (1831+3072*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (1831+3072*h)) = 1739+2916*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (1831+3072*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (1831+3072*h)) = 2609+4374*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (1831+3072*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (1831+3072*h)) = 3914+6561*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  constructor
  · rw [h10]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] <;> rfl

private theorem Y434 (h : Nat) : run 10 (Y (1831+3072*h)) = Y (434+729*h) ∧ trace 10 (Y (1831+3072*h)) = [1,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (1831+3072*h)) = 49457+82944*h := by unfold run Y; omega
  have p0 : run 0 (Y (1831+3072*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (1831+3072*h)) = 74186+124416*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (1831+3072*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (1831+3072*h)) = 37093+62208*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (1831+3072*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (1831+3072*h)) = 55640+93312*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (1831+3072*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (1831+3072*h)) = 27820+46656*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (1831+3072*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (1831+3072*h)) = 13910+23328*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (1831+3072*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (1831+3072*h)) = 6955+11664*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (1831+3072*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (1831+3072*h)) = 10433+17496*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (1831+3072*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (1831+3072*h)) = 15650+26244*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (1831+3072*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (1831+3072*h)) = 7825+13122*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (1831+3072*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (1831+3072*h)) = 11738+19683*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  constructor
  · rw [h10]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] <;> rfl

-- X: OOOEEOEEOO    Y: OEOEEEOOEO
theorem row434 (h : Nat) : Bridge (434+729*h) (1831+3072*h) 10
    [1,1,1,0,0,1,0,0,1,1] [1,0,1,0,0,0,1,1,0,1] :=
  ⟨(X434 h).1, (Y434 h).1, (X434 h).2, (Y434 h).2, by omega⟩

def Guards (u : Nat) := (u%243 = 29 ∨ u%243 = 110) ∨ u%2187 = 677 ∨ u%2187 = 1406 ∨ u%6561 = 2135 ∨ u%6561 = 6509 ∨ u%19683 = 4322 ∨ u%19683 = 10883 ∨ u%59049 = 17444 ∨ u%59049 = 56810 ∨ u%59049 = 37127 ∨ u%729 = 191 ∨ u%729 = 434
theorem coverage (u : Nat) (branch : u%81 = 29) : Guards u := by
  unfold Guards
  omega

theorem conditional (u : Nat) (branch : u%81 = 29) {C : Nat → Prop}
    (stable : ∀ n, C n ↔ C (F n)) :
    ∃ v, ¬ 3 ∣ (v+1) ∧ (P C v → (C (X u) → C (9*u+8)) → P C u) := by
  rcases coverage u branch with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
  · let k := u/81
    have eu : 29+81*k = u := by dsimp [k]; omega
    have rank := TernaryFamilies.rank9 k
    rw [eu] at rank
    have nz := rank.1.mpr (rank.2.1.mpr hg)
    have hx := (TernaryFamilies.X9 k).1
    have hy := (TernaryFamilies.Y9 k).1
    rw [eu] at hx hy
    exact ⟨187+512*k, by omega, TernaryFamilies.transfer stable hx hy⟩
  · have eu : u = 677+2187*(u/2187) := by omega
    have row := row677 (u/2187)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 1406+2187*(u/2187) := by omega
    have row := row1406 (u/2187)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 2135+6561*(u/6561) := by omega
    have row := row2135 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 6509+6561*(u/6561) := by omega
    have row := row6509 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 4322+19683*(u/19683) := by omega
    have row := row4322 (u/19683)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 10883+19683*(u/19683) := by omega
    have row := row10883 (u/19683)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 17444+59049*(u/59049) := by omega
    have row := row17444 (u/59049)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 56810+59049*(u/59049) := by omega
    have row := row56810 (u/59049)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 37127+59049*(u/59049) := by omega
    have row := row37127 (u/59049)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 191+729*(u/729) := by omega
    have row := row191 (u/729)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 434+729*(u/729) := by omega
    have row := row434 (u/729)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
end ElevenBridges29
