import SevenBridges74
namespace EightBridges74
open Nexo701 TernaryBridge SevenBridges74

private theorem X722 (h : Nat) : run 19 (X (173250+1572864*h)) = 9*(722+6561*h)+8 ∧ trace 19 (X (173250+1572864*h)) = [0,0,0,1,0,1,1,1,0,0,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (173250+1572864*h)) = 519752+4718592*h := by unfold run X; omega
  have p0 : run 0 (X (173250+1572864*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (173250+1572864*h)) = 259876+2359296*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (173250+1572864*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (173250+1572864*h)) = 129938+1179648*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (173250+1572864*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (173250+1572864*h)) = 64969+589824*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (173250+1572864*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (173250+1572864*h)) = 97454+884736*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (173250+1572864*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (173250+1572864*h)) = 48727+442368*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (173250+1572864*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (173250+1572864*h)) = 73091+663552*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (173250+1572864*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (173250+1572864*h)) = 109637+995328*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (173250+1572864*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (173250+1572864*h)) = 164456+1492992*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (173250+1572864*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (173250+1572864*h)) = 82228+746496*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (173250+1572864*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (173250+1572864*h)) = 41114+373248*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (173250+1572864*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (173250+1572864*h)) = 20557+186624*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (173250+1572864*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (173250+1572864*h)) = 30836+279936*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (173250+1572864*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (173250+1572864*h)) = 15418+139968*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (173250+1572864*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (173250+1572864*h)) = 7709+69984*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (173250+1572864*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (X (173250+1572864*h)) = 11564+104976*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (173250+1572864*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (173250+1572864*h)) = 5782+52488*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (173250+1572864*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (X (173250+1572864*h)) = 2891+26244*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (173250+1572864*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (173250+1572864*h)) = 4337+39366*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (173250+1572864*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (X (173250+1572864*h)) = 6506+59049*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  constructor
  · rw [h19]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18] <;> rfl

private theorem Y722 (h : Nat) : run 19 (Y (173250+1572864*h)) = Y (722+6561*h) ∧ trace 19 (Y (173250+1572864*h)) = [0,1,0,0,0,1,0,0,1,0,0,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (173250+1572864*h)) = 4677770+42467328*h := by unfold run Y; omega
  have p0 : run 0 (Y (173250+1572864*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (173250+1572864*h)) = 2338885+21233664*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (173250+1572864*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (173250+1572864*h)) = 3508328+31850496*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (173250+1572864*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (173250+1572864*h)) = 1754164+15925248*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (173250+1572864*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (173250+1572864*h)) = 877082+7962624*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (173250+1572864*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (173250+1572864*h)) = 438541+3981312*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (173250+1572864*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (173250+1572864*h)) = 657812+5971968*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (173250+1572864*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (173250+1572864*h)) = 328906+2985984*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (173250+1572864*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (173250+1572864*h)) = 164453+1492992*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (173250+1572864*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (173250+1572864*h)) = 246680+2239488*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (173250+1572864*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (173250+1572864*h)) = 123340+1119744*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (173250+1572864*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (173250+1572864*h)) = 61670+559872*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (173250+1572864*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (173250+1572864*h)) = 30835+279936*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (173250+1572864*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (173250+1572864*h)) = 46253+419904*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (173250+1572864*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (173250+1572864*h)) = 69380+629856*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (173250+1572864*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (173250+1572864*h)) = 34690+314928*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (173250+1572864*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (173250+1572864*h)) = 17345+157464*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (173250+1572864*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (Y (173250+1572864*h)) = 26018+236196*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (173250+1572864*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (173250+1572864*h)) = 13009+118098*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (173250+1572864*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (Y (173250+1572864*h)) = 19514+177147*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  constructor
  · rw [h19]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18] <;> rfl

-- X: EEEOEOOOEEEOEEOEEOO    Y: EOEEEOEEOEEEOOEEOEO
theorem row722 (h : Nat) : Bridge (722+6561*h) (173250+1572864*h) 19
    [0,0,0,1,0,1,1,1,0,0,0,1,0,0,1,0,0,1,1] [0,1,0,0,0,1,0,0,1,0,0,0,1,1,0,0,1,0,1] :=
  ⟨(X722 h).1, (Y722 h).1, (X722 h).2, (Y722 h).2, by omega⟩

private theorem X2909 (h : Nat) : run 18 (X (348768+786432*h)) = 9*(2909+6561*h)+8 ∧ trace 18 (X (348768+786432*h)) = [0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (348768+786432*h)) = 1046306+2359296*h := by unfold run X; omega
  have p0 : run 0 (X (348768+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (348768+786432*h)) = 523153+1179648*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (348768+786432*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (348768+786432*h)) = 784730+1769472*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (348768+786432*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (348768+786432*h)) = 392365+884736*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (348768+786432*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (348768+786432*h)) = 588548+1327104*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (348768+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (348768+786432*h)) = 294274+663552*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (348768+786432*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (348768+786432*h)) = 147137+331776*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (348768+786432*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (348768+786432*h)) = 220706+497664*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (348768+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (348768+786432*h)) = 110353+248832*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (348768+786432*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (348768+786432*h)) = 165530+373248*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (348768+786432*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (348768+786432*h)) = 82765+186624*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (348768+786432*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (348768+786432*h)) = 124148+279936*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (348768+786432*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (348768+786432*h)) = 62074+139968*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (348768+786432*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (348768+786432*h)) = 31037+69984*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (348768+786432*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (348768+786432*h)) = 46556+104976*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (348768+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (348768+786432*h)) = 23278+52488*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (348768+786432*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (348768+786432*h)) = 11639+26244*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (348768+786432*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (348768+786432*h)) = 17459+39366*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (348768+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (348768+786432*h)) = 26189+59049*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

private theorem Y2909 (h : Nat) : run 18 (Y (348768+786432*h)) = Y (2909+6561*h) ∧ trace 18 (Y (348768+786432*h)) = [0,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (348768+786432*h)) = 9416756+21233664*h := by unfold run Y; omega
  have p0 : run 0 (Y (348768+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (348768+786432*h)) = 4708378+10616832*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (348768+786432*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (348768+786432*h)) = 2354189+5308416*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (348768+786432*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (348768+786432*h)) = 3531284+7962624*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (348768+786432*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (348768+786432*h)) = 1765642+3981312*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (348768+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (348768+786432*h)) = 882821+1990656*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (348768+786432*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (348768+786432*h)) = 1324232+2985984*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (348768+786432*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (348768+786432*h)) = 662116+1492992*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (348768+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (348768+786432*h)) = 331058+746496*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (348768+786432*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (348768+786432*h)) = 165529+373248*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (348768+786432*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (348768+786432*h)) = 248294+559872*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (348768+786432*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (348768+786432*h)) = 124147+279936*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (348768+786432*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (348768+786432*h)) = 186221+419904*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (348768+786432*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (348768+786432*h)) = 279332+629856*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (348768+786432*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (348768+786432*h)) = 139666+314928*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (348768+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (348768+786432*h)) = 69833+157464*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (348768+786432*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (348768+786432*h)) = 104750+236196*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (348768+786432*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (348768+786432*h)) = 52375+118098*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (348768+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (Y (348768+786432*h)) = 78563+177147*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

-- X: EOEOEEOEOEOEEOEEOO    Y: EEOEEOEEEOEOOEEOEO
theorem row2909 (h : Nat) : Bridge (2909+6561*h) (348768+786432*h) 18
    [0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] [0,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X2909 h).1, (Y2909 h).1, (X2909 h).2, (Y2909 h).2, by omega⟩

private theorem X5096 (h : Nat) : run 18 (X (610912+786432*h)) = 9*(5096+6561*h)+8 ∧ trace 18 (X (610912+786432*h)) = [0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (610912+786432*h)) = 1832738+2359296*h := by unfold run X; omega
  have p0 : run 0 (X (610912+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (610912+786432*h)) = 916369+1179648*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (610912+786432*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (610912+786432*h)) = 1374554+1769472*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (610912+786432*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (610912+786432*h)) = 687277+884736*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (610912+786432*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (610912+786432*h)) = 1030916+1327104*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (610912+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (610912+786432*h)) = 515458+663552*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (610912+786432*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (610912+786432*h)) = 257729+331776*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (610912+786432*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (610912+786432*h)) = 386594+497664*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (610912+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (610912+786432*h)) = 193297+248832*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (610912+786432*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (610912+786432*h)) = 289946+373248*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (610912+786432*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (610912+786432*h)) = 144973+186624*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (610912+786432*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (610912+786432*h)) = 217460+279936*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (610912+786432*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (610912+786432*h)) = 108730+139968*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (610912+786432*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (610912+786432*h)) = 54365+69984*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (610912+786432*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (610912+786432*h)) = 81548+104976*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (610912+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (610912+786432*h)) = 40774+52488*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (610912+786432*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (610912+786432*h)) = 20387+26244*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (610912+786432*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (610912+786432*h)) = 30581+39366*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (610912+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (X (610912+786432*h)) = 45872+59049*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

private theorem Y5096 (h : Nat) : run 18 (Y (610912+786432*h)) = Y (5096+6561*h) ∧ trace 18 (Y (610912+786432*h)) = [0,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (610912+786432*h)) = 16494644+21233664*h := by unfold run Y; omega
  have p0 : run 0 (Y (610912+786432*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (610912+786432*h)) = 8247322+10616832*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (610912+786432*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (610912+786432*h)) = 4123661+5308416*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (610912+786432*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (610912+786432*h)) = 6185492+7962624*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (610912+786432*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (610912+786432*h)) = 3092746+3981312*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (610912+786432*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (610912+786432*h)) = 1546373+1990656*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (610912+786432*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (610912+786432*h)) = 2319560+2985984*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (610912+786432*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (610912+786432*h)) = 1159780+1492992*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (610912+786432*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (610912+786432*h)) = 579890+746496*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (610912+786432*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (610912+786432*h)) = 289945+373248*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (610912+786432*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (610912+786432*h)) = 434918+559872*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (610912+786432*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (610912+786432*h)) = 217459+279936*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (610912+786432*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (610912+786432*h)) = 326189+419904*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (610912+786432*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (610912+786432*h)) = 489284+629856*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (610912+786432*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (610912+786432*h)) = 244642+314928*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (610912+786432*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (610912+786432*h)) = 122321+157464*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (610912+786432*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (610912+786432*h)) = 183482+236196*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (610912+786432*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (610912+786432*h)) = 91741+118098*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (610912+786432*h)) % 2 = 1 := by rw [h17]; omega
  have h18 : run 18 (Y (610912+786432*h)) = 137612+177147*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  constructor
  · rw [h18]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17] <;> rfl

-- X: EOEOEEOEOEOEEOEEOO    Y: EEOEEOEEEOEOOEEOEO
theorem row5096 (h : Nat) : Bridge (5096+6561*h) (610912+786432*h) 18
    [0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,1] [0,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X5096 h).1, (Y5096 h).1, (X5096 h).2, (Y5096 h).2, by omega⟩

private theorem X3881 (h : Nat) : run 14 (X (29079+49152*h)) = 9*(3881+6561*h)+8 ∧ trace 14 (X (29079+49152*h)) = [1,1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (29079+49152*h)) = 87239+147456*h := by unfold run X; omega
  have p0 : run 0 (X (29079+49152*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (29079+49152*h)) = 130859+221184*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (29079+49152*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (29079+49152*h)) = 196289+331776*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (29079+49152*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (29079+49152*h)) = 294434+497664*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (29079+49152*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (29079+49152*h)) = 147217+248832*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (29079+49152*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (29079+49152*h)) = 220826+373248*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (29079+49152*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (29079+49152*h)) = 110413+186624*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (29079+49152*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (29079+49152*h)) = 165620+279936*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (29079+49152*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (29079+49152*h)) = 82810+139968*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (29079+49152*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (29079+49152*h)) = 41405+69984*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (29079+49152*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (29079+49152*h)) = 62108+104976*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (29079+49152*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (29079+49152*h)) = 31054+52488*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (29079+49152*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (29079+49152*h)) = 15527+26244*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (29079+49152*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (29079+49152*h)) = 23291+39366*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (29079+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (29079+49152*h)) = 34937+59049*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

private theorem Y3881 (h : Nat) : run 14 (Y (29079+49152*h)) = Y (3881+6561*h) ∧ trace 14 (Y (29079+49152*h)) = [1,0,1,0,1,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (29079+49152*h)) = 785153+1327104*h := by unfold run Y; omega
  have p0 : run 0 (Y (29079+49152*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (29079+49152*h)) = 1177730+1990656*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (29079+49152*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (29079+49152*h)) = 588865+995328*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (29079+49152*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (29079+49152*h)) = 883298+1492992*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (29079+49152*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (29079+49152*h)) = 441649+746496*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (29079+49152*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (29079+49152*h)) = 662474+1119744*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (29079+49152*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (29079+49152*h)) = 331237+559872*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (29079+49152*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (29079+49152*h)) = 496856+839808*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (29079+49152*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (29079+49152*h)) = 248428+419904*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (29079+49152*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (29079+49152*h)) = 124214+209952*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (29079+49152*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (29079+49152*h)) = 62107+104976*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (29079+49152*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (29079+49152*h)) = 93161+157464*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (29079+49152*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (29079+49152*h)) = 139742+236196*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (29079+49152*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (29079+49152*h)) = 69871+118098*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (29079+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (29079+49152*h)) = 104807+177147*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

-- X: OOOEOEOEEOEEOO    Y: OEOEOEOEEEOOEO
theorem row3881 (h : Nat) : Bridge (3881+6561*h) (29079+49152*h) 14
    [1,1,1,0,1,0,1,0,0,1,0,0,1,1] [1,0,1,0,1,0,1,0,0,0,1,1,0,1] :=
  ⟨(X3881 h).1, (Y3881 h).1, (X3881 h).2, (Y3881 h).2, by omega⟩

private theorem X6068 (h : Nat) : run 14 (X (45463+49152*h)) = 9*(6068+6561*h)+8 ∧ trace 14 (X (45463+49152*h)) = [1,1,1,0,1,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (45463+49152*h)) = 136391+147456*h := by unfold run X; omega
  have p0 : run 0 (X (45463+49152*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (45463+49152*h)) = 204587+221184*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (45463+49152*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (45463+49152*h)) = 306881+331776*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (45463+49152*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (45463+49152*h)) = 460322+497664*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (45463+49152*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (45463+49152*h)) = 230161+248832*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (45463+49152*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (45463+49152*h)) = 345242+373248*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (45463+49152*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (45463+49152*h)) = 172621+186624*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (45463+49152*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (45463+49152*h)) = 258932+279936*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (45463+49152*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (45463+49152*h)) = 129466+139968*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (45463+49152*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (45463+49152*h)) = 64733+69984*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (45463+49152*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (X (45463+49152*h)) = 97100+104976*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (45463+49152*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (45463+49152*h)) = 48550+52488*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (45463+49152*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (45463+49152*h)) = 24275+26244*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (45463+49152*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (45463+49152*h)) = 36413+39366*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (45463+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (X (45463+49152*h)) = 54620+59049*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

private theorem Y6068 (h : Nat) : run 14 (Y (45463+49152*h)) = Y (6068+6561*h) ∧ trace 14 (Y (45463+49152*h)) = [1,0,1,0,1,0,1,0,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (45463+49152*h)) = 1227521+1327104*h := by unfold run Y; omega
  have p0 : run 0 (Y (45463+49152*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (45463+49152*h)) = 1841282+1990656*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (45463+49152*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (45463+49152*h)) = 920641+995328*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (45463+49152*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (45463+49152*h)) = 1380962+1492992*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (45463+49152*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (45463+49152*h)) = 690481+746496*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (45463+49152*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (45463+49152*h)) = 1035722+1119744*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (45463+49152*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (45463+49152*h)) = 517861+559872*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (45463+49152*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (45463+49152*h)) = 776792+839808*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (45463+49152*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (45463+49152*h)) = 388396+419904*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (45463+49152*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (45463+49152*h)) = 194198+209952*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (45463+49152*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (45463+49152*h)) = 97099+104976*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (45463+49152*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (45463+49152*h)) = 145649+157464*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (45463+49152*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (45463+49152*h)) = 218474+236196*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (45463+49152*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (45463+49152*h)) = 109237+118098*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (45463+49152*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (45463+49152*h)) = 163856+177147*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  constructor
  · rw [h14]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13] <;> rfl

-- X: OOOEOEOEEOEEOO    Y: OEOEOEOEEEOOEO
theorem row6068 (h : Nat) : Bridge (6068+6561*h) (45463+49152*h) 14
    [1,1,1,0,1,0,1,0,0,1,0,0,1,1] [1,0,1,0,1,0,1,0,0,0,1,1,0,1] :=
  ⟨(X6068 h).1, (Y6068 h).1, (X6068 h).2, (Y6068 h).2, by omega⟩

private theorem X1694 (h : Nat) : run 16 (X (16927+196608*h)) = 9*(1694+19683*h)+8 ∧ trace 16 (X (16927+196608*h)) = [1,1,1,1,1,0,0,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (16927+196608*h)) = 50783+589824*h := by unfold run X; omega
  have p0 : run 0 (X (16927+196608*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (16927+196608*h)) = 76175+884736*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (16927+196608*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (16927+196608*h)) = 114263+1327104*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (16927+196608*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (16927+196608*h)) = 171395+1990656*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (16927+196608*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (16927+196608*h)) = 257093+2985984*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (16927+196608*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (16927+196608*h)) = 385640+4478976*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (16927+196608*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (16927+196608*h)) = 192820+2239488*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (16927+196608*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (16927+196608*h)) = 96410+1119744*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (16927+196608*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (16927+196608*h)) = 48205+559872*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (16927+196608*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (16927+196608*h)) = 72308+839808*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (16927+196608*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (16927+196608*h)) = 36154+419904*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (16927+196608*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (16927+196608*h)) = 18077+209952*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (16927+196608*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (16927+196608*h)) = 27116+314928*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (16927+196608*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (16927+196608*h)) = 13558+157464*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (16927+196608*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (16927+196608*h)) = 6779+78732*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (16927+196608*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (X (16927+196608*h)) = 10169+118098*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (16927+196608*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (16927+196608*h)) = 15254+177147*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  constructor
  · rw [h16]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> rfl

private theorem Y1694 (h : Nat) : run 16 (Y (16927+196608*h)) = Y (1694+19683*h) ∧ trace 16 (Y (16927+196608*h)) = [1,0,1,1,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (16927+196608*h)) = 457049+5308416*h := by unfold run Y; omega
  have p0 : run 0 (Y (16927+196608*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (16927+196608*h)) = 685574+7962624*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (16927+196608*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (16927+196608*h)) = 342787+3981312*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (16927+196608*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (16927+196608*h)) = 514181+5971968*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (16927+196608*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (16927+196608*h)) = 771272+8957952*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (16927+196608*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (16927+196608*h)) = 385636+4478976*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (16927+196608*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (16927+196608*h)) = 192818+2239488*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (16927+196608*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (16927+196608*h)) = 96409+1119744*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (16927+196608*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (16927+196608*h)) = 144614+1679616*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (16927+196608*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (16927+196608*h)) = 72307+839808*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (16927+196608*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (16927+196608*h)) = 108461+1259712*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (16927+196608*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (16927+196608*h)) = 162692+1889568*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (16927+196608*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (16927+196608*h)) = 81346+944784*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (16927+196608*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (16927+196608*h)) = 40673+472392*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (16927+196608*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (16927+196608*h)) = 61010+708588*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (16927+196608*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (16927+196608*h)) = 30505+354294*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (16927+196608*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (16927+196608*h)) = 45758+531441*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  constructor
  · rw [h16]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> rfl

-- X: OOOOOEEEOEEOEEOO    Y: OEOOEEEOEOOEEOEO
theorem row1694 (h : Nat) : Bridge (1694+19683*h) (16927+196608*h) 16
    [1,1,1,1,1,0,0,0,1,0,0,1,0,0,1,1] [1,0,1,1,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X1694 h).1, (Y1694 h).1, (X1694 h).2, (Y1694 h).2, by omega⟩

private theorem X8255 (h : Nat) : run 24 (X (21110757+50331648*h)) = 9*(8255+19683*h)+8 ∧ trace 24 (X (21110757+50331648*h)) = [1,0,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (21110757+50331648*h)) = 63332273+150994944*h := by unfold run X; omega
  have p0 : run 0 (X (21110757+50331648*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (21110757+50331648*h)) = 94998410+226492416*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (21110757+50331648*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (21110757+50331648*h)) = 47499205+113246208*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (21110757+50331648*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (21110757+50331648*h)) = 71248808+169869312*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (21110757+50331648*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (21110757+50331648*h)) = 35624404+84934656*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (21110757+50331648*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (21110757+50331648*h)) = 17812202+42467328*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (21110757+50331648*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (21110757+50331648*h)) = 8906101+21233664*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (21110757+50331648*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (21110757+50331648*h)) = 13359152+31850496*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (21110757+50331648*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (21110757+50331648*h)) = 6679576+15925248*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (21110757+50331648*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (21110757+50331648*h)) = 3339788+7962624*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (21110757+50331648*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (21110757+50331648*h)) = 1669894+3981312*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (21110757+50331648*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (21110757+50331648*h)) = 834947+1990656*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (21110757+50331648*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (21110757+50331648*h)) = 1252421+2985984*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (21110757+50331648*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (X (21110757+50331648*h)) = 1878632+4478976*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (21110757+50331648*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (21110757+50331648*h)) = 939316+2239488*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (21110757+50331648*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (21110757+50331648*h)) = 469658+1119744*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (21110757+50331648*h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (X (21110757+50331648*h)) = 234829+559872*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (X (21110757+50331648*h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (21110757+50331648*h)) = 352244+839808*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (X (21110757+50331648*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (X (21110757+50331648*h)) = 176122+419904*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (X (21110757+50331648*h)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (X (21110757+50331648*h)) = 88061+209952*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (X (21110757+50331648*h)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (X (21110757+50331648*h)) = 132092+314928*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (X (21110757+50331648*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (X (21110757+50331648*h)) = 66046+157464*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (X (21110757+50331648*h)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (X (21110757+50331648*h)) = 33023+78732*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (X (21110757+50331648*h)) % 2 = 1 := by rw [h22]; omega
  have h23 : run 23 (X (21110757+50331648*h)) = 49535+118098*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (X (21110757+50331648*h)) % 2 = 1 := by rw [h23]; omega
  have h24 : run 24 (X (21110757+50331648*h)) = 74303+177147*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  constructor
  · rw [h24]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23] <;> rfl

private theorem Y8255 (h : Nat) : run 24 (Y (21110757+50331648*h)) = Y (8255+19683*h) ∧ trace 24 (Y (21110757+50331648*h)) = [1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (21110757+50331648*h)) = 569990459+1358954496*h := by unfold run Y; omega
  have p0 : run 0 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (21110757+50331648*h)) = 854985689+2038431744*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (21110757+50331648*h)) = 1282478534+3057647616*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (21110757+50331648*h)) = 641239267+1528823808*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (21110757+50331648*h)) = 961858901+2293235712*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (21110757+50331648*h)) = 1442788352+3439853568*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (21110757+50331648*h)) = 721394176+1719926784*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (21110757+50331648*h)) = 360697088+859963392*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (21110757+50331648*h)) = 180348544+429981696*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (21110757+50331648*h)) = 90174272+214990848*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (21110757+50331648*h)) = 45087136+107495424*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (21110757+50331648*h)) = 22543568+53747712*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (21110757+50331648*h)) = 11271784+26873856*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (21110757+50331648*h)) = 5635892+13436928*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (21110757+50331648*h)) = 2817946+6718464*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (21110757+50331648*h)) = 1408973+3359232*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (21110757+50331648*h)) = 2113460+5038848*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  have p16 : run 16 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (21110757+50331648*h)) = 1056730+2519424*h := by
    rw [run, h16]
    unfold F
    split <;> omega
  have p17 : run 17 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (21110757+50331648*h)) = 528365+1259712*h := by
    rw [run, h17]
    unfold F
    split <;> omega
  have p18 : run 18 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h18]; omega
  have h19 : run 19 (Y (21110757+50331648*h)) = 792548+1889568*h := by
    rw [run, h18]
    unfold F
    split <;> omega
  have p19 : run 19 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h19]; omega
  have h20 : run 20 (Y (21110757+50331648*h)) = 396274+944784*h := by
    rw [run, h19]
    unfold F
    split <;> omega
  have p20 : run 20 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h20]; omega
  have h21 : run 21 (Y (21110757+50331648*h)) = 198137+472392*h := by
    rw [run, h20]
    unfold F
    split <;> omega
  have p21 : run 21 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h21]; omega
  have h22 : run 22 (Y (21110757+50331648*h)) = 297206+708588*h := by
    rw [run, h21]
    unfold F
    split <;> omega
  have p22 : run 22 (Y (21110757+50331648*h)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (Y (21110757+50331648*h)) = 148603+354294*h := by
    rw [run, h22]
    unfold F
    split <;> omega
  have p23 : run 23 (Y (21110757+50331648*h)) % 2 = 1 := by rw [h23]; omega
  have h24 : run 24 (Y (21110757+50331648*h)) = 222905+531441*h := by
    rw [run, h23]
    unfold F
    split <;> omega
  constructor
  · rw [h24]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23] <;> rfl

-- X: OEOEEEOEEEEOOEEEOEEOEEOO    Y: OOEOOEEEEEEEEEEOEEOEEOEO
theorem row8255 (h : Nat) : Bridge (8255+19683*h) (21110757+50331648*h) 24
    [1,0,1,0,0,0,1,0,0,0,0,1,1,0,0,0,1,0,0,1,0,0,1,1] [1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,1] :=
  ⟨(X8255 h).1, (Y8255 h).1, (X8255 h).2, (Y8255 h).2, by omega⟩

private theorem X14816 (h : Nat) : run 16 (X (147999+196608*h)) = 9*(14816+19683*h)+8 ∧ trace 16 (X (147999+196608*h)) = [1,1,1,1,1,0,0,0,1,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (147999+196608*h)) = 443999+589824*h := by unfold run X; omega
  have p0 : run 0 (X (147999+196608*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (147999+196608*h)) = 665999+884736*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (X (147999+196608*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (147999+196608*h)) = 998999+1327104*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (X (147999+196608*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (147999+196608*h)) = 1498499+1990656*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (X (147999+196608*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (X (147999+196608*h)) = 2247749+2985984*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (X (147999+196608*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (147999+196608*h)) = 3371624+4478976*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (X (147999+196608*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (147999+196608*h)) = 1685812+2239488*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (X (147999+196608*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (147999+196608*h)) = 842906+1119744*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (X (147999+196608*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (147999+196608*h)) = 421453+559872*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (X (147999+196608*h)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (X (147999+196608*h)) = 632180+839808*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (X (147999+196608*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (147999+196608*h)) = 316090+419904*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (X (147999+196608*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (X (147999+196608*h)) = 158045+209952*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (X (147999+196608*h)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (X (147999+196608*h)) = 237068+314928*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (X (147999+196608*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (147999+196608*h)) = 118534+157464*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (X (147999+196608*h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (147999+196608*h)) = 59267+78732*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (X (147999+196608*h)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (X (147999+196608*h)) = 88901+118098*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (X (147999+196608*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (147999+196608*h)) = 133352+177147*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  constructor
  · rw [h16]
    omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> rfl

private theorem Y14816 (h : Nat) : run 16 (Y (147999+196608*h)) = Y (14816+19683*h) ∧ trace 16 (Y (147999+196608*h)) = [1,0,1,1,0,0,0,1,0,1,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (147999+196608*h)) = 3995993+5308416*h := by unfold run Y; omega
  have p0 : run 0 (Y (147999+196608*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (147999+196608*h)) = 5993990+7962624*h := by
    rw [run, h0]
    unfold F
    split <;> omega
  have p1 : run 1 (Y (147999+196608*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (147999+196608*h)) = 2996995+3981312*h := by
    rw [run, h1]
    unfold F
    split <;> omega
  have p2 : run 2 (Y (147999+196608*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (147999+196608*h)) = 4495493+5971968*h := by
    rw [run, h2]
    unfold F
    split <;> omega
  have p3 : run 3 (Y (147999+196608*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (147999+196608*h)) = 6743240+8957952*h := by
    rw [run, h3]
    unfold F
    split <;> omega
  have p4 : run 4 (Y (147999+196608*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (147999+196608*h)) = 3371620+4478976*h := by
    rw [run, h4]
    unfold F
    split <;> omega
  have p5 : run 5 (Y (147999+196608*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (147999+196608*h)) = 1685810+2239488*h := by
    rw [run, h5]
    unfold F
    split <;> omega
  have p6 : run 6 (Y (147999+196608*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (147999+196608*h)) = 842905+1119744*h := by
    rw [run, h6]
    unfold F
    split <;> omega
  have p7 : run 7 (Y (147999+196608*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (147999+196608*h)) = 1264358+1679616*h := by
    rw [run, h7]
    unfold F
    split <;> omega
  have p8 : run 8 (Y (147999+196608*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (147999+196608*h)) = 632179+839808*h := by
    rw [run, h8]
    unfold F
    split <;> omega
  have p9 : run 9 (Y (147999+196608*h)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (147999+196608*h)) = 948269+1259712*h := by
    rw [run, h9]
    unfold F
    split <;> omega
  have p10 : run 10 (Y (147999+196608*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (147999+196608*h)) = 1422404+1889568*h := by
    rw [run, h10]
    unfold F
    split <;> omega
  have p11 : run 11 (Y (147999+196608*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (147999+196608*h)) = 711202+944784*h := by
    rw [run, h11]
    unfold F
    split <;> omega
  have p12 : run 12 (Y (147999+196608*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (147999+196608*h)) = 355601+472392*h := by
    rw [run, h12]
    unfold F
    split <;> omega
  have p13 : run 13 (Y (147999+196608*h)) % 2 = 1 := by rw [h13]; omega
  have h14 : run 14 (Y (147999+196608*h)) = 533402+708588*h := by
    rw [run, h13]
    unfold F
    split <;> omega
  have p14 : run 14 (Y (147999+196608*h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (147999+196608*h)) = 266701+354294*h := by
    rw [run, h14]
    unfold F
    split <;> omega
  have p15 : run 15 (Y (147999+196608*h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (Y (147999+196608*h)) = 400052+531441*h := by
    rw [run, h15]
    unfold F
    split <;> omega
  constructor
  · rw [h16]
    unfold Y; omega
  · simp only [trace, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15] <;> rfl

-- X: OOOOOEEEOEEOEEOO    Y: OEOOEEEOEOOEEOEO
theorem row14816 (h : Nat) : Bridge (14816+19683*h) (147999+196608*h) 16
    [1,1,1,1,1,0,0,0,1,0,0,1,0,0,1,1] [1,0,1,1,0,0,0,1,0,1,1,0,0,1,0,1] :=
  ⟨(X14816 h).1, (Y14816 h).1, (X14816 h).2, (Y14816 h).2, by omega⟩

def Guard722 (u : Nat) := u%6561 = 722 ∨ u%6561 = 2909 ∨ u%6561 = 5096
private theorem split722 (u : Nat) (hr : u%2187 = 722) : Guard722 u := by
  unfold Guard722
  omega

theorem conditional722 (u : Nat) (hr : u%2187 = 722) {C : Nat → Prop}
    (stable : ∀ n, C n ↔ C (F n)) :
    ∃ v, ¬ 3 ∣ (v+1) ∧ (P C v → (C (X u) → C (9*u+8)) → P C u) := by
  rcases split722 u hr with hg | hg | hg
  · have eu : u = 722+6561*(u/6561) := by omega
    have row := row722 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 2909+6561*(u/6561) := by omega
    have row := row2909 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 5096+6561*(u/6561) := by omega
    have row := row5096 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩

def Guard1694 (u : Nat) := u%6561 = 3881 ∨ u%6561 = 6068 ∨ u%19683 = 1694 ∨ u%19683 = 8255 ∨ u%19683 = 14816
private theorem split1694 (u : Nat) (hr : u%2187 = 1694) : Guard1694 u := by
  unfold Guard1694
  omega

theorem conditional1694 (u : Nat) (hr : u%2187 = 1694) {C : Nat → Prop}
    (stable : ∀ n, C n ↔ C (F n)) :
    ∃ v, ¬ 3 ∣ (v+1) ∧ (P C v → (C (X u) → C (9*u+8)) → P C u) := by
  rcases split1694 u hr with hg | hg | hg | hg | hg
  · have eu : u = 3881+6561*(u/6561) := by omega
    have row := row3881 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 6068+6561*(u/6561) := by omega
    have row := row6068 (u/6561)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 1694+19683*(u/19683) := by omega
    have row := row1694 (u/19683)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 8255+19683*(u/19683) := by omega
    have row := row8255 (u/19683)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩
  · have eu : u = 14816+19683*(u/19683) := by omega
    have row := row14816 (u/19683)
    rw [← eu] at row
    exact ⟨_, row.2.2.2.2, SevenBridges74.conditional row stable⟩

theorem coverage (u : Nat) (branch : u%81 = 74) : Covered u ∨ Guard722 u ∨ Guard1694 u := by
  by_cases old : Covered u
  · exact Or.inl old
  · rcases (SevenBridges74.coverage u branch).mp old with a | b
    · exact Or.inr (Or.inl (split722 u a))
    · exact Or.inr (Or.inr (split1694 u b))
end EightBridges74
