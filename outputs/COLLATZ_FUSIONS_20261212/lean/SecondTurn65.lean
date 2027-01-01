import ExitSeven65
namespace SecondTurn65
open Nexo701 TernaryBridge
private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

theorem guard (t : Nat) : 64 ∣ (5*(296+729*t)-1) ↔ t%64=45 := by omega

-- OOOEEOEE
theorem X8 (h : Nat) : run 8 (X (4903+6912*h)) = (4655+6561*h) ∧ trace 8 (X (4903+6912*h)) = [1,1,1,0,0,1,0,0] := by
  have h0 : run 0 (X (4903+6912*h)) = 14711+20736*h := by unfold run X; omega
  have p0 : run 0 (X (4903+6912*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (4903+6912*h)) = 22067+31104*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (4903+6912*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (4903+6912*h)) = 33101+46656*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (4903+6912*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (4903+6912*h)) = 49652+69984*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (4903+6912*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (4903+6912*h)) = 24826+34992*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (4903+6912*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (4903+6912*h)) = 12413+17496*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (4903+6912*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (4903+6912*h)) = 18620+26244*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (4903+6912*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (4903+6912*h)) = 9310+13122*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (4903+6912*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (4903+6912*h)) = 4655+6561*h := by rw [run,h7]; unfold F; split <;> omega
  exact ⟨by rw [h8] <;> omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7] <;> rfl⟩

-- OEOEEEOO
theorem Y8 (h : Nat) : run 8 (Y (4903+6912*h)) = 9*(4655+6561*h)-1 ∧ trace 8 (Y (4903+6912*h)) = [1,0,1,0,0,0,1,1] := by
  have h0 : run 0 (Y (4903+6912*h)) = 132401+186624*h := by unfold run Y; omega
  have p0 : run 0 (Y (4903+6912*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (4903+6912*h)) = 198602+279936*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (4903+6912*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (4903+6912*h)) = 99301+139968*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (4903+6912*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (4903+6912*h)) = 148952+209952*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (4903+6912*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (Y (4903+6912*h)) = 74476+104976*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (4903+6912*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (4903+6912*h)) = 37238+52488*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (4903+6912*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (4903+6912*h)) = 18619+26244*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (4903+6912*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (4903+6912*h)) = 27929+39366*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (4903+6912*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (4903+6912*h)) = 41894+59049*h := by rw [run,h7]; unfold F; split <;> omega
  exact ⟨by rw [h8] <;> omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7] <;> rfl⟩

theorem source8 (h : Nat) : X (4903+6912*h) = 14711+20736*h ∧ X (4903+6912*h) % 9 = 5 ∧ ¬3 ∣ ((4903+6912*h)+1) := by unfold X; omega
theorem oriented8 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat) (pv : P C (4903+6912*h)) :
    C (4655+6561*h) → C (9*(4655+6561*h)-1) := by
  rw [← (Y8 h).1, ← (X8 h).1]
  exact fun hc => (along stable _ _).mp (pv ((along stable _ _).mpr hc))

-- EOOEE
theorem X5 (h : Nat) : run 5 (X (76+96*h)) = (65+81*h) ∧ trace 5 (X (76+96*h)) = [0,1,1,0,0] := by
  have h0 : run 0 (X (76+96*h)) = 230+288*h := by unfold run X; omega
  have p0 : run 0 (X (76+96*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (76+96*h)) = 115+144*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (76+96*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (76+96*h)) = 173+216*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (76+96*h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (76+96*h)) = 260+324*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (76+96*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (76+96*h)) = 130+162*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (76+96*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (76+96*h)) = 65+81*h := by rw [run,h4]; unfold F; split <;> omega
  exact ⟨by rw [h5] <;> omega, by simp only [trace,p0,p1,p2,p3,p4] <;> rfl⟩

-- EEEOO
theorem Y5 (h : Nat) : run 5 (Y (76+96*h)) = 9*(65+81*h)-1 ∧ trace 5 (Y (76+96*h)) = [0,0,0,1,1] := by
  have h0 : run 0 (Y (76+96*h)) = 2072+2592*h := by unfold run Y; omega
  have p0 : run 0 (Y (76+96*h)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (76+96*h)) = 1036+1296*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (76+96*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (76+96*h)) = 518+648*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (76+96*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (76+96*h)) = 259+324*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (76+96*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (76+96*h)) = 389+486*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (76+96*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (76+96*h)) = 584+729*h := by rw [run,h4]; unfold F; split <;> omega
  exact ⟨by rw [h5] <;> omega, by simp only [trace,p0,p1,p2,p3,p4] <;> rfl⟩

theorem source5 (h : Nat) : X (76+96*h) = 230+288*h ∧ X (76+96*h) % 9 = 5 ∧ ¬3 ∣ ((76+96*h)+1) := by unfold X; omega
theorem oriented5 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat) (pv : P C (76+96*h)) :
    C (65+81*h) → C (9*(65+81*h)-1) := by
  rw [← (Y5 h).1, ← (X5 h).1]
  exact fun hc => (along stable _ _).mp (pv ((along stable _ _).mpr hc))

-- OOEEOEE
theorem X7 (h : Nat) : run 7 (X (7355+10368*h)) = (4655+6561*h) ∧ trace 7 (X (7355+10368*h)) = [1,1,0,0,1,0,0] := by
  have h0 : run 0 (X (7355+10368*h)) = 22067+31104*h := by unfold run X; omega
  have p0 : run 0 (X (7355+10368*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (7355+10368*h)) = 33101+46656*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (7355+10368*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (7355+10368*h)) = 49652+69984*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (7355+10368*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (7355+10368*h)) = 24826+34992*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (7355+10368*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (7355+10368*h)) = 12413+17496*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (7355+10368*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (7355+10368*h)) = 18620+26244*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (7355+10368*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (7355+10368*h)) = 9310+13122*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (7355+10368*h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (7355+10368*h)) = 4655+6561*h := by rw [run,h6]; unfold F; split <;> omega
  exact ⟨by rw [h7] <;> omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6] <;> rfl⟩

-- OEEOEEO
theorem Y7 (h : Nat) : run 7 (Y (7355+10368*h)) = 9*(4655+6561*h)-1 ∧ trace 7 (Y (7355+10368*h)) = [1,0,0,1,0,0,1] := by
  have h0 : run 0 (Y (7355+10368*h)) = 198605+279936*h := by unfold run Y; omega
  have p0 : run 0 (Y (7355+10368*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (7355+10368*h)) = 297908+419904*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (7355+10368*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (7355+10368*h)) = 148954+209952*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (7355+10368*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (7355+10368*h)) = 74477+104976*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (7355+10368*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (7355+10368*h)) = 111716+157464*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (7355+10368*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (7355+10368*h)) = 55858+78732*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (7355+10368*h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (7355+10368*h)) = 27929+39366*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (7355+10368*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (7355+10368*h)) = 41894+59049*h := by rw [run,h6]; unfold F; split <;> omega
  exact ⟨by rw [h7] <;> omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6] <;> rfl⟩

-- OOEEOOOOEEOEE
theorem X13 (h : Nat) : run 13 (X (575003+663552*h)) = (460523+531441*h) ∧ trace 13 (X (575003+663552*h)) = [1,1,0,0,1,1,1,1,0,0,1,0,0] := by
  have h0 : run 0 (X (575003+663552*h)) = 1725011+1990656*h := by unfold run X; omega
  have p0 : run 0 (X (575003+663552*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (575003+663552*h)) = 2587517+2985984*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (575003+663552*h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (575003+663552*h)) = 3881276+4478976*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (575003+663552*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (575003+663552*h)) = 1940638+2239488*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (575003+663552*h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (575003+663552*h)) = 970319+1119744*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (575003+663552*h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (X (575003+663552*h)) = 1455479+1679616*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (575003+663552*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (575003+663552*h)) = 2183219+2519424*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (575003+663552*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (575003+663552*h)) = 3274829+3779136*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (575003+663552*h)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (X (575003+663552*h)) = 4912244+5668704*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (575003+663552*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (575003+663552*h)) = 2456122+2834352*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (575003+663552*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (575003+663552*h)) = 1228061+1417176*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (575003+663552*h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (575003+663552*h)) = 1842092+2125764*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (575003+663552*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (575003+663552*h)) = 921046+1062882*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (575003+663552*h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (575003+663552*h)) = 460523+531441*h := by rw [run,h12]; unfold F; split <;> omega
  exact ⟨by rw [h13] <;> omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12] <;> rfl⟩

-- OEEOEOOEEEEEO
theorem Y13 (h : Nat) : run 13 (Y (575003+663552*h)) = (460523+531441*h) ∧ trace 13 (Y (575003+663552*h)) = [1,0,0,1,0,1,1,0,0,0,0,0,1] := by
  have h0 : run 0 (Y (575003+663552*h)) = 15525101+17915904*h := by unfold run Y; omega
  have p0 : run 0 (Y (575003+663552*h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (575003+663552*h)) = 23287652+26873856*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (575003+663552*h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (575003+663552*h)) = 11643826+13436928*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (575003+663552*h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (575003+663552*h)) = 5821913+6718464*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (575003+663552*h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (575003+663552*h)) = 8732870+10077696*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (575003+663552*h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (575003+663552*h)) = 4366435+5038848*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (575003+663552*h)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (575003+663552*h)) = 6549653+7558272*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (575003+663552*h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (575003+663552*h)) = 9824480+11337408*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (575003+663552*h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (575003+663552*h)) = 4912240+5668704*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (575003+663552*h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (575003+663552*h)) = 2456120+2834352*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (575003+663552*h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (575003+663552*h)) = 1228060+1417176*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (575003+663552*h)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (575003+663552*h)) = 614030+708588*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (575003+663552*h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (575003+663552*h)) = 307015+354294*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (575003+663552*h)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (575003+663552*h)) = 460523+531441*h := by rw [run,h12]; unfold F; split <;> omega
  exact ⟨by rw [h13] <;> omega, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12] <;> rfl⟩

theorem secondTurn {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat)
    (pv : P C (4903+6912*h)) : P C (7355+10368*h) := by
  intro hx
  have a := (along stable 7 _).mp hx
  rw [(X7 h).1] at a
  apply (along stable 7 _).mpr
  rw [(Y7 h).1]
  exact oriented8 stable h pv a

theorem meet13 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat) :
    P C (575003+663552*h) := by
  intro hx
  have a := (along stable 13 _).mp hx
  rw [(X13 h).1] at a
  apply (along stable 13 _).mpr
  rwa [(Y13 h).1]

end SecondTurn65
