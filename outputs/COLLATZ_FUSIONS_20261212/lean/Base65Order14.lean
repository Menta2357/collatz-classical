import ShortBase701
namespace Base65Order14
open Nexo701 TernaryBridge
def w (h : Nat) := 3+162*h
def s (h : Nat) := 16384*w h
def S (h : Nat) := ShortBase701.shift (s h)
def J (w : Nat) := (3^12*w-5)/2
variable {C : Nat → Prop}
private theorem along (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) : C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

-- OO
theorem X2 (h : Nat) : run 2 (X (s h-1))=331775+17915904*h ∧ trace 2 (X (s h-1))=[1,1] := by
  have h0 : run 0 (X (s h-1))=147455+7962624*h := by unfold run; unfold X s w; omega
  have p0 : run 0 (X (s h-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (s h-1))=221183+11943936*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (s h-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X (s h-1))=331775+17915904*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem X10 (h : Nat) : run 10 (X (S h-1))=331775+17915904*h ∧ trace 10 (X (S h-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (S h-1))=113245856+6115295232*h := by unfold run; unfold X S ShortBase701.shift s w; omega
  have p0 : run 0 (X (S h-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (S h-1))=56622928+3057647616*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (S h-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (S h-1))=28311464+1528823808*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (S h-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (S h-1))=14155732+764411904*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (S h-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (S h-1))=7077866+382205952*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (S h-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (S h-1))=3538933+191102976*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (S h-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (S h-1))=5308400+286654464*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (S h-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (S h-1))=2654200+143327232*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (S h-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (S h-1))=1327100+71663616*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (S h-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (S h-1))=663550+35831808*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (S h-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (S h-1))=331775+17915904*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨by rw [h10] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOOE
theorem Y14 (h : Nat) : run 14 (Y (s h-1))=3^12*w h-5 ∧ trace 14 (Y (s h-1))=[1,0,1,1,0,1,1,0,1,1,0,1,1,0] := by
  have h0 : run 0 (Y (s h-1))=1327097+71663616*h := by unfold run; unfold Y s w; omega
  have p0 : run 0 (Y (s h-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (s h-1))=1990646+107495424*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (s h-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y (s h-1))=995323+53747712*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (s h-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (s h-1))=1492985+80621568*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (s h-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (s h-1))=2239478+120932352*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (s h-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (s h-1))=1119739+60466176*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (s h-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (s h-1))=1679609+90699264*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (s h-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (s h-1))=2519414+136048896*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (s h-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y (s h-1))=1259707+68024448*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (s h-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y (s h-1))=1889561+102036672*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (s h-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y (s h-1))=2834342+153055008*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (s h-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (s h-1))=1417171+76527504*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (s h-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (s h-1))=2125757+114791256*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (s h-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (s h-1))=3188636+172186884*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (s h-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (s h-1))=1594318+86093442*h := by rw [run,h13]; unfold F; split <;> omega
  exact ⟨by rw [h14] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOOE
theorem Y22 (h : Nat) : run 22 (Y (S h-1))=3^13*w h-14 ∧ trace 22 (Y (S h-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0] := by
  have h0 : run 0 (Y (S h-1))=1019212706+55037657088*h := by unfold run; unfold Y S ShortBase701.shift s w; omega
  have p0 : run 0 (Y (S h-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (S h-1))=509606353+27518828544*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (S h-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (S h-1))=764409530+41278242816*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (S h-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (S h-1))=382204765+20639121408*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (S h-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (S h-1))=573307148+30958682112*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (S h-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (S h-1))=286653574+15479341056*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (S h-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (S h-1))=143326787+7739670528*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (S h-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (S h-1))=214990181+11609505792*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (S h-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (S h-1))=322485272+17414258688*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (S h-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (S h-1))=161242636+8707129344*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (S h-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (S h-1))=80621318+4353564672*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (S h-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (S h-1))=40310659+2176782336*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (S h-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (S h-1))=60465989+3265173504*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (S h-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (S h-1))=90698984+4897760256*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (S h-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (S h-1))=45349492+2448880128*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (S h-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (S h-1))=22674746+1224440064*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (S h-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (S h-1))=11337373+612220032*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (S h-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (S h-1))=17006060+918330048*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (S h-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (S h-1))=8503030+459165024*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (S h-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (S h-1))=4251515+229582512*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (S h-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (S h-1))=6377273+344373768*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (S h-1))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (S h-1))=9565910+516560652*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (S h-1))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (S h-1))=4782955+258280326*h := by rw [run,h21]; unfold F; split <;> omega
  exact ⟨by rw [h22] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21] <;> rfl⟩

-- OEOOEOOEOOEOOEE
theorem Y15 (h : Nat) : run 15 (Y (s h-1))=J (w h) ∧ trace 15 (Y (s h-1))=[1,0,1,1,0,1,1,0,1,1,0,1,1,0,0] := by
  have h0 : run 0 (Y (s h-1))=1327097+71663616*h := by unfold run; unfold Y s w; omega
  have p0 : run 0 (Y (s h-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (s h-1))=1990646+107495424*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (s h-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y (s h-1))=995323+53747712*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (s h-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (s h-1))=1492985+80621568*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (s h-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (s h-1))=2239478+120932352*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (s h-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (s h-1))=1119739+60466176*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (s h-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (s h-1))=1679609+90699264*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (s h-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (s h-1))=2519414+136048896*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (s h-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y (s h-1))=1259707+68024448*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (s h-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y (s h-1))=1889561+102036672*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (s h-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y (s h-1))=2834342+153055008*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (s h-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (s h-1))=1417171+76527504*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (s h-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (s h-1))=2125757+114791256*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (s h-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (s h-1))=3188636+172186884*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (s h-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (s h-1))=1594318+86093442*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (s h-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (s h-1))=797159+43046721*h := by rw [run,h14]; unfold F; split <;> omega
  exact ⟨by rw [h15] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOOEO
theorem Y23 (h : Nat) : run 23 (Y (S h-1))=9*J (w h)+2 ∧ trace 23 (Y (S h-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0,1] := by
  have h0 : run 0 (Y (S h-1))=1019212706+55037657088*h := by unfold run; unfold Y S ShortBase701.shift s w; omega
  have p0 : run 0 (Y (S h-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (S h-1))=509606353+27518828544*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (S h-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (S h-1))=764409530+41278242816*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (S h-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (S h-1))=382204765+20639121408*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (S h-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (S h-1))=573307148+30958682112*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (S h-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (S h-1))=286653574+15479341056*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (S h-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (S h-1))=143326787+7739670528*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (S h-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (S h-1))=214990181+11609505792*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (S h-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (S h-1))=322485272+17414258688*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (S h-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (S h-1))=161242636+8707129344*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (S h-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (S h-1))=80621318+4353564672*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (S h-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (S h-1))=40310659+2176782336*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (S h-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (S h-1))=60465989+3265173504*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (S h-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (S h-1))=90698984+4897760256*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (S h-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (S h-1))=45349492+2448880128*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (S h-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (S h-1))=22674746+1224440064*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (S h-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (S h-1))=11337373+612220032*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (S h-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (S h-1))=17006060+918330048*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (S h-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (S h-1))=8503030+459165024*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (S h-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (S h-1))=4251515+229582512*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (S h-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (S h-1))=6377273+344373768*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (S h-1))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (S h-1))=9565910+516560652*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (S h-1))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (S h-1))=4782955+258280326*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (S h-1))%2=1 := by rw [h22]; omega
  have h23 : run 23 (Y (S h-1))=7174433+387420489*h := by rw [run,h22]; unfold F; split <;> omega
  exact ⟨by rw [h23] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22] <;> rfl⟩

-- EE
theorem cutL165 (h : Nat) : run 2 (J (165+648*h))=(10960970+43046721*h) ∧ trace 2 (J (165+648*h))=[0,0] := by
  have h0 : run 0 (J (165+648*h))=43843880+172186884*h := by unfold run; unfold J; omega
  have p0 : run 0 (J (165+648*h))%2=0 := by rw [h0]; omega
  have h1 : run 1 (J (165+648*h))=21921940+86093442*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (J (165+648*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (J (165+648*h))=10960970+43046721*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- EO
theorem cutR165 (h : Nat) : run 2 (9*J (165+648*h)+2)=27*(10960970+43046721*h)+2 ∧ trace 2 (9*J (165+648*h)+2)=[0,1] := by
  have h0 : run 0 (9*J (165+648*h)+2)=394594922+1549681956*h := by unfold run; unfold J; omega
  have p0 : run 0 (9*J (165+648*h)+2)%2=0 := by rw [h0]; omega
  have h1 : run 1 (9*J (165+648*h)+2)=197297461+774840978*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (9*J (165+648*h)+2)%2=1 := by rw [h1]; omega
  have h2 : run 2 (9*J (165+648*h)+2)=295946192+1162261467*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- OEEOOOEOOOEEEOOOOEEEO
theorem known165 (h : Nat) : run 21 (X (389283817+1528823808*h))=27*(10960970+43046721*h)+2 ∧ trace 21 (X (389283817+1528823808*h))=[1,0,0,1,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,0,1] := by
  have h0 : run 0 (X (389283817+1528823808*h))=1167851453+4586471424*h := by unfold run; unfold X; omega
  have p0 : run 0 (X (389283817+1528823808*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (389283817+1528823808*h))=1751777180+6879707136*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (389283817+1528823808*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (389283817+1528823808*h))=875888590+3439853568*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (389283817+1528823808*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (389283817+1528823808*h))=437944295+1719926784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (389283817+1528823808*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (X (389283817+1528823808*h))=656916443+2579890176*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (389283817+1528823808*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (389283817+1528823808*h))=985374665+3869835264*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (389283817+1528823808*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (389283817+1528823808*h))=1478061998+5804752896*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (389283817+1528823808*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (389283817+1528823808*h))=739030999+2902376448*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (389283817+1528823808*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (389283817+1528823808*h))=1108546499+4353564672*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (389283817+1528823808*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (389283817+1528823808*h))=1662819749+6530347008*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (389283817+1528823808*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (389283817+1528823808*h))=2494229624+9795520512*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (389283817+1528823808*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (X (389283817+1528823808*h))=1247114812+4897760256*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (389283817+1528823808*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (389283817+1528823808*h))=623557406+2448880128*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (389283817+1528823808*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (X (389283817+1528823808*h))=311778703+1224440064*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (389283817+1528823808*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (389283817+1528823808*h))=467668055+1836660096*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (389283817+1528823808*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (389283817+1528823808*h))=701502083+2754990144*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (389283817+1528823808*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (389283817+1528823808*h))=1052253125+4132485216*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (389283817+1528823808*h))%2=1 := by rw [h16]; omega
  have h17 : run 17 (X (389283817+1528823808*h))=1578379688+6198727824*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (389283817+1528823808*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (389283817+1528823808*h))=789189844+3099363912*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (389283817+1528823808*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (389283817+1528823808*h))=394594922+1549681956*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (389283817+1528823808*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (X (389283817+1528823808*h))=197297461+774840978*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (X (389283817+1528823808*h))%2=1 := by rw [h20]; omega
  have h21 : run 21 (X (389283817+1528823808*h))=295946192+1162261467*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨by rw [h21] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

-- OOOEOOEOEEOEEEEEEEEEE
theorem unknown165 (h : Nat) : run 21 (Y (389283817+1528823808*h))=(10960970+43046721*h) ∧ trace 21 (Y (389283817+1528823808*h))=[1,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0] := by
  have h0 : run 0 (Y (389283817+1528823808*h))=10510663079+41278242816*h := by unfold run; unfold Y; omega
  have p0 : run 0 (Y (389283817+1528823808*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (389283817+1528823808*h))=15765994619+61917364224*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (389283817+1528823808*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (389283817+1528823808*h))=23648991929+92876046336*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (389283817+1528823808*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (389283817+1528823808*h))=35473487894+139314069504*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (389283817+1528823808*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (Y (389283817+1528823808*h))=17736743947+69657034752*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (389283817+1528823808*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (Y (389283817+1528823808*h))=26605115921+104485552128*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (389283817+1528823808*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (389283817+1528823808*h))=39907673882+156728328192*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (389283817+1528823808*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (389283817+1528823808*h))=19953836941+78364164096*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (389283817+1528823808*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (389283817+1528823808*h))=29930755412+117546246144*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (389283817+1528823808*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (389283817+1528823808*h))=14965377706+58773123072*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (389283817+1528823808*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (389283817+1528823808*h))=7482688853+29386561536*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (389283817+1528823808*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (389283817+1528823808*h))=11224033280+44079842304*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (389283817+1528823808*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (389283817+1528823808*h))=5612016640+22039921152*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (389283817+1528823808*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (389283817+1528823808*h))=2806008320+11019960576*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (389283817+1528823808*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (389283817+1528823808*h))=1403004160+5509980288*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (389283817+1528823808*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (389283817+1528823808*h))=701502080+2754990144*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (389283817+1528823808*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (389283817+1528823808*h))=350751040+1377495072*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (389283817+1528823808*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (389283817+1528823808*h))=175375520+688747536*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (389283817+1528823808*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (389283817+1528823808*h))=87687760+344373768*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (389283817+1528823808*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (389283817+1528823808*h))=43843880+172186884*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (389283817+1528823808*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (Y (389283817+1528823808*h))=21921940+86093442*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (389283817+1528823808*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (Y (389283817+1528823808*h))=10960970+43046721*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨by rw [h21] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

theorem source165 (h : Nat) : X (389283817+1528823808*h)=1167851453+4586471424*h ∧ X (389283817+1528823808*h)%9=5 ∧ ¬3 ∣ ((389283817+1528823808*h)+1) ∧ ((389283817+1528823808*h)+1)%4=2 := by unfold X; omega
theorem reverse165 (stable : ∀ n, C n ↔ C (F n)) (h : Nat) (pv : P C (389283817+1528823808*h)) : C (9*J (165+648*h)+2) → C (J (165+648*h)) := by
  intro c
  have a := (along stable 2 _).mp c
  rw [(cutR165 h).1, ← (known165 h).1] at a
  have z := (along stable 21 _).mp (pv ((along stable 21 _).mpr a))
  rw [(unknown165 h).1, ← (cutL165 h).1] at z
  exact (along stable 2 _).mpr z

-- EO
theorem cutL489 (h : Nat) : run 2 (J (489+648*h))=(97452992+129140163*h) ∧ trace 2 (J (489+648*h))=[0,1] := by
  have h0 : run 0 (J (489+648*h))=129937322+172186884*h := by unfold run; unfold J; omega
  have p0 : run 0 (J (489+648*h))%2=0 := by rw [h0]; omega
  have h1 : run 1 (J (489+648*h))=64968661+86093442*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (J (489+648*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (J (489+648*h))=97452992+129140163*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- EE
theorem cutR489 (h : Nat) : run 2 (9*J (489+648*h)+2)=3*(97452992+129140163*h)-1 ∧ trace 2 (9*J (489+648*h)+2)=[0,0] := by
  have h0 : run 0 (9*J (489+648*h)+2)=1169435900+1549681956*h := by unfold run; unfold J; omega
  have p0 : run 0 (9*J (489+648*h)+2)%2=0 := by rw [h0]; omega
  have h1 : run 1 (9*J (489+648*h)+2)=584717950+774840978*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (9*J (489+648*h)+2)%2=0 := by rw [h1]; omega
  have h2 : run 2 (9*J (489+648*h)+2)=292358975+387420489*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- OEEOOOEOOOEEEOOOOEEEE
theorem known489 (h : Nat) : run 21 (X (1153695721+1528823808*h))=3*(97452992+129140163*h)-1 ∧ trace 21 (X (1153695721+1528823808*h))=[1,0,0,1,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,0,0] := by
  have h0 : run 0 (X (1153695721+1528823808*h))=3461087165+4586471424*h := by unfold run; unfold X; omega
  have p0 : run 0 (X (1153695721+1528823808*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (1153695721+1528823808*h))=5191630748+6879707136*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (1153695721+1528823808*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (1153695721+1528823808*h))=2595815374+3439853568*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (1153695721+1528823808*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (1153695721+1528823808*h))=1297907687+1719926784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (1153695721+1528823808*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (X (1153695721+1528823808*h))=1946861531+2579890176*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (1153695721+1528823808*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (1153695721+1528823808*h))=2920292297+3869835264*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (1153695721+1528823808*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (1153695721+1528823808*h))=4380438446+5804752896*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (1153695721+1528823808*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (1153695721+1528823808*h))=2190219223+2902376448*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (1153695721+1528823808*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (1153695721+1528823808*h))=3285328835+4353564672*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (1153695721+1528823808*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (1153695721+1528823808*h))=4927993253+6530347008*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (1153695721+1528823808*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (1153695721+1528823808*h))=7391989880+9795520512*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (1153695721+1528823808*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (X (1153695721+1528823808*h))=3695994940+4897760256*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (1153695721+1528823808*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (1153695721+1528823808*h))=1847997470+2448880128*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (1153695721+1528823808*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (X (1153695721+1528823808*h))=923998735+1224440064*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (1153695721+1528823808*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (1153695721+1528823808*h))=1385998103+1836660096*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (1153695721+1528823808*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (1153695721+1528823808*h))=2078997155+2754990144*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (1153695721+1528823808*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (1153695721+1528823808*h))=3118495733+4132485216*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (1153695721+1528823808*h))%2=1 := by rw [h16]; omega
  have h17 : run 17 (X (1153695721+1528823808*h))=4677743600+6198727824*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (1153695721+1528823808*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (1153695721+1528823808*h))=2338871800+3099363912*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (1153695721+1528823808*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (1153695721+1528823808*h))=1169435900+1549681956*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (1153695721+1528823808*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (X (1153695721+1528823808*h))=584717950+774840978*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (X (1153695721+1528823808*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (X (1153695721+1528823808*h))=292358975+387420489*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨by rw [h21] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

-- OOOEOOEOEEOEEEEEEEEEO
theorem unknown489 (h : Nat) : run 21 (Y (1153695721+1528823808*h))=(97452992+129140163*h) ∧ trace 21 (Y (1153695721+1528823808*h))=[1,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,1] := by
  have h0 : run 0 (Y (1153695721+1528823808*h))=31149784487+41278242816*h := by unfold run; unfold Y; omega
  have p0 : run 0 (Y (1153695721+1528823808*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (1153695721+1528823808*h))=46724676731+61917364224*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (1153695721+1528823808*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (1153695721+1528823808*h))=70087015097+92876046336*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (1153695721+1528823808*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (1153695721+1528823808*h))=105130522646+139314069504*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (1153695721+1528823808*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (Y (1153695721+1528823808*h))=52565261323+69657034752*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (1153695721+1528823808*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (Y (1153695721+1528823808*h))=78847891985+104485552128*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (1153695721+1528823808*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (1153695721+1528823808*h))=118271837978+156728328192*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (1153695721+1528823808*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (1153695721+1528823808*h))=59135918989+78364164096*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (1153695721+1528823808*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (1153695721+1528823808*h))=88703878484+117546246144*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (1153695721+1528823808*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (1153695721+1528823808*h))=44351939242+58773123072*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (1153695721+1528823808*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (1153695721+1528823808*h))=22175969621+29386561536*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (1153695721+1528823808*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (1153695721+1528823808*h))=33263954432+44079842304*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (1153695721+1528823808*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (1153695721+1528823808*h))=16631977216+22039921152*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (1153695721+1528823808*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (1153695721+1528823808*h))=8315988608+11019960576*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (1153695721+1528823808*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (1153695721+1528823808*h))=4157994304+5509980288*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (1153695721+1528823808*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (1153695721+1528823808*h))=2078997152+2754990144*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (1153695721+1528823808*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (1153695721+1528823808*h))=1039498576+1377495072*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (1153695721+1528823808*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (1153695721+1528823808*h))=519749288+688747536*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (1153695721+1528823808*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (1153695721+1528823808*h))=259874644+344373768*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (1153695721+1528823808*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (1153695721+1528823808*h))=129937322+172186884*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (1153695721+1528823808*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (Y (1153695721+1528823808*h))=64968661+86093442*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (1153695721+1528823808*h))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (1153695721+1528823808*h))=97452992+129140163*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨by rw [h21] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

theorem source489 (h : Nat) : X (1153695721+1528823808*h)=3461087165+4586471424*h ∧ X (1153695721+1528823808*h)%9=5 ∧ ¬3 ∣ ((1153695721+1528823808*h)+1) ∧ ((1153695721+1528823808*h)+1)%4=2 := by unfold X; omega
theorem reverse489 (stable : ∀ n, C n ↔ C (F n)) (h : Nat) (pv : P C (1153695721+1528823808*h)) : C (9*J (489+648*h)+2) → C (J (489+648*h)) := by
  intro c
  have a := (along stable 2 _).mp c
  rw [(cutR489 h).1, ← (known489 h).1] at a
  have z := (along stable 21 _).mp (pv ((along stable 21 _).mpr a))
  rw [(unknown489 h).1, ← (cutL489 h).1] at z
  exact (along stable 2 _).mpr z

-- O
theorem cutL3 (h : Nat) : run 1 (J (3+324*h))=(1195739+129140163*h) ∧ trace 1 (J (3+324*h))=[1] := by
  have h0 : run 0 (J (3+324*h))=797159+86093442*h := by unfold run; unfold J; omega
  have p0 : run 0 (J (3+324*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (J (3+324*h))=1195739+129140163*h := by rw [run,h0]; unfold F; split <;> omega
  exact ⟨by rw [h1] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0] <;> rfl⟩

-- O
theorem cutR3 (h : Nat) : run 1 (9*J (3+324*h)+2)=9*(1195739+129140163*h)-1 ∧ trace 1 (9*J (3+324*h)+2)=[1] := by
  have h0 : run 0 (9*J (3+324*h)+2)=7174433+774840978*h := by unfold run; unfold J; omega
  have p0 : run 0 (9*J (3+324*h)+2)%2=1 := by rw [h0]; omega
  have h1 : run 1 (9*J (3+324*h)+2)=10761650+1162261467*h := by rw [run,h0]; unfold F; split <;> omega
  exact ⟨by rw [h1] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0] <;> rfl⟩

-- OEEOOOEOOOEEEOOOOEEO
theorem known3 (h : Nat) : run 20 (X (7077865+764411904*h))=9*(1195739+129140163*h)-1 ∧ trace 20 (X (7077865+764411904*h))=[1,0,0,1,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,1] := by
  have h0 : run 0 (X (7077865+764411904*h))=21233597+2293235712*h := by unfold run; unfold X; omega
  have p0 : run 0 (X (7077865+764411904*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (7077865+764411904*h))=31850396+3439853568*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (7077865+764411904*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (7077865+764411904*h))=15925198+1719926784*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (7077865+764411904*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (7077865+764411904*h))=7962599+859963392*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (7077865+764411904*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (X (7077865+764411904*h))=11943899+1289945088*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (7077865+764411904*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (7077865+764411904*h))=17915849+1934917632*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (7077865+764411904*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (7077865+764411904*h))=26873774+2902376448*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (7077865+764411904*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (7077865+764411904*h))=13436887+1451188224*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (7077865+764411904*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (7077865+764411904*h))=20155331+2176782336*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (7077865+764411904*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (7077865+764411904*h))=30232997+3265173504*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (7077865+764411904*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (7077865+764411904*h))=45349496+4897760256*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (7077865+764411904*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (X (7077865+764411904*h))=22674748+2448880128*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (7077865+764411904*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (7077865+764411904*h))=11337374+1224440064*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (7077865+764411904*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (X (7077865+764411904*h))=5668687+612220032*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (7077865+764411904*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (7077865+764411904*h))=8503031+918330048*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (7077865+764411904*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (7077865+764411904*h))=12754547+1377495072*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (7077865+764411904*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (7077865+764411904*h))=19131821+2066242608*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (7077865+764411904*h))%2=1 := by rw [h16]; omega
  have h17 : run 17 (X (7077865+764411904*h))=28697732+3099363912*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (7077865+764411904*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (7077865+764411904*h))=14348866+1549681956*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (7077865+764411904*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (7077865+764411904*h))=7174433+774840978*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (7077865+764411904*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (X (7077865+764411904*h))=10761650+1162261467*h := by rw [run,h19]; unfold F; split <;> omega
  exact ⟨by rw [h20] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19] <;> rfl⟩

-- OOOEOOEOEEOEEEEEEEEO
theorem unknown3 (h : Nat) : run 20 (Y (7077865+764411904*h))=(1195739+129140163*h) ∧ trace 20 (Y (7077865+764411904*h))=[1,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1] := by
  have h0 : run 0 (Y (7077865+764411904*h))=191102375+20639121408*h := by unfold run; unfold Y; omega
  have p0 : run 0 (Y (7077865+764411904*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (7077865+764411904*h))=286653563+30958682112*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (7077865+764411904*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (7077865+764411904*h))=429980345+46438023168*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (7077865+764411904*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (7077865+764411904*h))=644970518+69657034752*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (7077865+764411904*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (Y (7077865+764411904*h))=322485259+34828517376*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (7077865+764411904*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (Y (7077865+764411904*h))=483727889+52242776064*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (7077865+764411904*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (7077865+764411904*h))=725591834+78364164096*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (7077865+764411904*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (7077865+764411904*h))=362795917+39182082048*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (7077865+764411904*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (7077865+764411904*h))=544193876+58773123072*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (7077865+764411904*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (7077865+764411904*h))=272096938+29386561536*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (7077865+764411904*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (7077865+764411904*h))=136048469+14693280768*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (7077865+764411904*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (7077865+764411904*h))=204072704+22039921152*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (7077865+764411904*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (7077865+764411904*h))=102036352+11019960576*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (7077865+764411904*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (7077865+764411904*h))=51018176+5509980288*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (7077865+764411904*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (7077865+764411904*h))=25509088+2754990144*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (7077865+764411904*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (7077865+764411904*h))=12754544+1377495072*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (7077865+764411904*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (7077865+764411904*h))=6377272+688747536*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (7077865+764411904*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (7077865+764411904*h))=3188636+344373768*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (7077865+764411904*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (7077865+764411904*h))=1594318+172186884*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (7077865+764411904*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (7077865+764411904*h))=797159+86093442*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (7077865+764411904*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (7077865+764411904*h))=1195739+129140163*h := by rw [run,h19]; unfold F; split <;> omega
  exact ⟨by rw [h20] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19] <;> rfl⟩

theorem source3 (h : Nat) : X (7077865+764411904*h)=21233597+2293235712*h ∧ X (7077865+764411904*h)%9=5 ∧ ¬3 ∣ ((7077865+764411904*h)+1) ∧ ((7077865+764411904*h)+1)%4=2 := by unfold X; omega
theorem reverse3 (stable : ∀ n, C n ↔ C (F n)) (h : Nat) (pv : P C (7077865+764411904*h)) : C (9*J (3+324*h)+2) → C (J (3+324*h)) := by
  intro c
  have a := (along stable 1 _).mp c
  rw [(cutR3 h).1, ← (known3 h).1] at a
  have z := (along stable 20 _).mp (pv ((along stable 20 _).mpr a))
  rw [(unknown3 h).1, ← (cutL3 h).1] at z
  exact (along stable 1 _).mpr z

theorem cover (h : Nat) : (∃ k, w h=165+648*k) ∨ (∃ k, w h=489+648*k) ∨ (∃ k, w h=3+324*k) := by
  unfold w
  by_cases e : h%2=0
  · exact Or.inr (Or.inr ⟨h/2,by omega⟩)
  · by_cases e' : h%4=1
    · exact Or.inl ⟨h/4,by omega⟩
    · exact Or.inr (Or.inl ⟨h/4,by omega⟩)

theorem bridge (stable : ∀ n, C n ↔ C (F n)) (b0 : ShortBase701.Base0 C) (h : Nat)
    (ps : P C (S h-1)) : P C (s h-1) := by
  intro hx
  have a := (along stable 2 _).mp hx
  rw [(X2 h).1, ← (X10 h).1] at a
  have c := (along stable 23 _).mp (ps ((along stable 10 _).mpr a))
  rw [(Y23 h).1] at c
  apply (along stable 15 _).mpr
  rw [(Y15 h).1]
  rcases cover h with ⟨k,eq⟩ | ⟨k,eq⟩ | ⟨k,eq⟩ <;> rw [eq] at c ⊢
  · exact reverse165 stable k (b0 _ (source165 k).2.2.1 (by have := (source165 k).2.2.2; omega)) c
  · exact reverse489 stable k (b0 _ (source489 k).2.2.1 (by have := (source489 k).2.2.2; omega)) c
  · exact reverse3 stable k (b0 _ (source3 k).2.2.1 (by have := (source3 k).2.2.2; omega)) c

-- EE
theorem shiftCutX (h : Nat) : run 2 (X (S h-1))=28311464+1528823808*h ∧ trace 2 (X (S h-1))=[0,0] := by
  have h0 : run 0 (X (S h-1))=113245856+6115295232*h := by unfold run; unfold X S ShortBase701.shift s w; omega
  have p0 : run 0 (X (S h-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (S h-1))=56622928+3057647616*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (S h-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (S h-1))=28311464+1528823808*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- EO
theorem shiftCutZ (h : Nat) : run 2 (9*(S h-1)+8)=254803178+13759414272*h ∧ trace 2 (9*(S h-1)+8)=[0,1] := by
  have h0 : run 0 (9*(S h-1)+8)=339737570+18345885696*h := by unfold run; unfold S ShortBase701.shift s w; omega
  have p0 : run 0 (9*(S h-1)+8)%2=0 := by rw [h0]; omega
  have h1 : run 1 (9*(S h-1)+8)=169868785+9172942848*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (9*(S h-1)+8)%2=1 := by rw [h1]; omega
  have h2 : run 2 (9*(S h-1)+8)=254803178+13759414272*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨by rw [h2] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1] <;> rfl⟩

-- OOOEO
theorem dropCutX (h : Nat) : run 5 (X (33554327+1811939328*h))=254803178+13759414272*h ∧ trace 5 (X (33554327+1811939328*h))=[1,1,1,0,1] := by
  have h0 : run 0 (X (33554327+1811939328*h))=100662983+5435817984*h := by unfold run; unfold X; omega
  have p0 : run 0 (X (33554327+1811939328*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (33554327+1811939328*h))=150994475+8153726976*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (33554327+1811939328*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X (33554327+1811939328*h))=226491713+12230590464*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (33554327+1811939328*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (X (33554327+1811939328*h))=339737570+18345885696*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (33554327+1811939328*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (33554327+1811939328*h))=169868785+9172942848*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (33554327+1811939328*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (33554327+1811939328*h))=254803178+13759414272*h := by rw [run,h4]; unfold F; split <;> omega
  exact ⟨by rw [h5] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4] <;> rfl⟩

-- OOOEE
theorem dropCutZ (h : Nat) : run 5 (9*(33554327+1811939328*h)+8)=254803178+13759414272*h ∧ trace 5 (9*(33554327+1811939328*h)+8)=[1,1,1,0,0] := by
  have h0 : run 0 (9*(33554327+1811939328*h)+8)=301988951+16307453952*h := by simp only [run]; omega
  have p0 : run 0 (9*(33554327+1811939328*h)+8)%2=1 := by rw [h0]; omega
  have h1 : run 1 (9*(33554327+1811939328*h)+8)=452983427+24461180928*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (9*(33554327+1811939328*h)+8)%2=1 := by rw [h1]; omega
  have h2 : run 2 (9*(33554327+1811939328*h)+8)=679475141+36691771392*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (9*(33554327+1811939328*h)+8)%2=1 := by rw [h2]; omega
  have h3 : run 3 (9*(33554327+1811939328*h)+8)=1019212712+55037657088*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (9*(33554327+1811939328*h)+8)%2=0 := by rw [h3]; omega
  have h4 : run 4 (9*(33554327+1811939328*h)+8)=509606356+27518828544*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (9*(33554327+1811939328*h)+8)%2=0 := by rw [h4]; omega
  have h5 : run 5 (9*(33554327+1811939328*h)+8)=254803178+13759414272*h := by rw [run,h4]; unfold F; split <;> omega
  exact ⟨by rw [h5] <;> (first | omega | (simp only [J,Base65Order14.w]; omega)), by simp only [trace,p0,p1,p2,p3,p4] <;> rfl⟩

theorem shifted (stable : ∀ n, C n ↔ C (F n)) (b0 : ShortBase701.Base0 C) (h : Nat) : P C (S h-1) := by
  have row := TernaryReduction.row3_3 (4194290+226492416*h)
  have eu : 8+9*(4194290+226492416*h)=S h-1 := by unfold S ShortBase701.shift s w; omega
  have ev : 7+8*(4194290+226492416*h)=(33554327+1811939328*h) := by omega
  rw [eu,ev] at row
  apply TernaryFamilies.transfer stable row.1 row.2.1
  · have anchor := TernaryReduction.row9_8 (1242752+67108864*h)
    have eq : 23+27*(1242752+67108864*h)=(33554327+1811939328*h) := by omega
    rw [eq] at anchor
    apply TernaryFamilies.transfer stable anchor.1 anchor.2.1 (b0 _ (by omega) (by omega))
    intro x
    have z := (along stable 5 _).mp x
    rw [(dropCutX h).1] at z
    apply (along stable 5 _).mpr
    rwa [(dropCutZ h).1]
  · intro x
    let a := 9437154+509607936*h
    have ex : X a=run 2 (X (S h-1)) := by rw [(shiftCutX h).1]; unfold X a; omega
    have ey : Y a=run 2 (9*(S h-1)+8) := by rw [(shiftCutZ h).1]; unfold Y a; omega
    have z := (along stable 2 _).mp x
    rw [← ex] at z
    have p := b0 a (by dsimp [a]; omega) (by dsimp [a]; omega) z
    apply (along stable 2 _).mpr
    rwa [← ey]

theorem guard (u : Nat) (gu : u%81=65) (div : 16384 ∣ (u+1)) (short : ¬32768 ∣ (u+1)) :
    ∃ h, u+1=s h := by
  unfold s w
  obtain ⟨k,hk⟩ := div
  have r : k%162=3 := by omega
  exact ⟨k/162,by omega⟩

theorem structural (stable : ∀ n, C n ↔ C (F n)) (b0 : ShortBase701.Base0 C)
    (b65 : ∀ u, u%81=65 → ¬16384 ∣ (u+1) → P C u) : ∀ u, P C u := by
  apply ShortBase701.structural stable b0
  intro u gu sh
  by_cases d : 16384 ∣ (u+1)
  · obtain ⟨h,he⟩ := guard u gu d sh
    have e : s h-1=u := by omega
    rw [← e]
    exact bridge stable b0 h (shifted stable b0 h)
  · exact b65 u gu d
end Base65Order14
