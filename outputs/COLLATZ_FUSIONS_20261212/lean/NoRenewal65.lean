import TernaryBridge
namespace NoRenewal65
open Nexo701 TernaryBridge
def u (h : Nat) := 551+648*h
def v (h : Nat) := 334821+393216*h

theorem guard (t : Nat) : t%4=3 ↔ ∃ h, 65+162*t=u h := by
  unfold u
  constructor
  · intro ht; exact ⟨t/4,by omega⟩
  · rintro ⟨h,e⟩; omega

theorem source (h : Nat) : X (v h)=1004465+1179648*h ∧ X (v h)%9=2 ∧ ¬3 ∣ (v h+1) := by
  unfold X v; omega

-- OOO
theorem X3 (h : Nat) : run 3 (X (u h)) = 5588+6561*h ∧ trace 3 (X (u h)) = [1,1,1] := by
  have h0 : run 0 (X (u h)) = 1655+1944*h := by unfold run X u; omega
  have p0 : run 0 (X (u h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (u h)) = 2483+2916*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (u h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (u h)) = 3725+4374*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (u h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (u h)) = 5588+6561*h := by rw [run,h2]; unfold F; split <;> omega
  exact ⟨h3, by simp only [trace,p0,p1,p2] <;> rfl⟩

-- OEO
theorem Y3 (h : Nat) : run 3 (Y (u h)) = 16760+19683*h ∧ trace 3 (Y (u h)) = [1,0,1] := by
  have h0 : run 0 (Y (u h)) = 14897+17496*h := by unfold run Y u; omega
  have p0 : run 0 (Y (u h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (u h)) = 22346+26244*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (u h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (u h)) = 11173+13122*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (u h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (u h)) = 16760+19683*h := by rw [run,h2]; unfold F; split <;> omega
  exact ⟨h3, by simp only [trace,p0,p1,p2] <;> rfl⟩

-- OEOEEEOEEEOEEEEOO
theorem X17 (h : Nat) : run 17 (X (v h)) = 5588+6561*h ∧ trace 17 (X (v h)) = [1,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,1] := by
  have h0 : run 0 (X (v h)) = 1004465+1179648*h := by unfold run X v; omega
  have p0 : run 0 (X (v h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (v h)) = 1506698+1769472*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (v h)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (v h)) = 753349+884736*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (v h)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (X (v h)) = 1130024+1327104*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (v h)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (v h)) = 565012+663552*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (v h)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (v h)) = 282506+331776*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (v h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (X (v h)) = 141253+165888*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (v h)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (X (v h)) = 211880+248832*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (v h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (v h)) = 105940+124416*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (v h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (v h)) = 52970+62208*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (v h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (v h)) = 26485+31104*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (v h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (X (v h)) = 39728+46656*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (v h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (X (v h)) = 19864+23328*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (v h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (X (v h)) = 9932+11664*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (v h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (X (v h)) = 4966+5832*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (v h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (X (v h)) = 2483+2916*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (v h)) % 2 = 1 := by rw [h15]; omega
  have h16 : run 16 (X (v h)) = 3725+4374*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (v h)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (X (v h)) = 5588+6561*h := by rw [run,h16]; unfold F; split <;> omega
  exact ⟨h17, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16] <;> rfl⟩

-- OOEOOEEEEEOEEEEEE
theorem Y17 (h : Nat) : run 17 (Y (v h)) = 16760+19683*h ∧ trace 17 (Y (v h)) = [1,1,0,1,1,0,0,0,0,0,1,0,0,0,0,0,0] := by
  have h0 : run 0 (Y (v h)) = 9040187+10616832*h := by unfold run Y v; omega
  have p0 : run 0 (Y (v h)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (v h)) = 13560281+15925248*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (v h)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (v h)) = 20340422+23887872*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (v h)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (v h)) = 10170211+11943936*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (v h)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (v h)) = 15255317+17915904*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (v h)) % 2 = 1 := by rw [h4]; omega
  have h5 : run 5 (Y (v h)) = 22882976+26873856*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (v h)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (v h)) = 11441488+13436928*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (v h)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (Y (v h)) = 5720744+6718464*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (v h)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (v h)) = 2860372+3359232*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (v h)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (v h)) = 1430186+1679616*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (v h)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (v h)) = 715093+839808*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (v h)) % 2 = 1 := by rw [h10]; omega
  have h11 : run 11 (Y (v h)) = 1072640+1259712*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (v h)) % 2 = 0 := by rw [h11]; omega
  have h12 : run 12 (Y (v h)) = 536320+629856*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (v h)) % 2 = 0 := by rw [h12]; omega
  have h13 : run 13 (Y (v h)) = 268160+314928*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (v h)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (v h)) = 134080+157464*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (v h)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (v h)) = 67040+78732*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (v h)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (v h)) = 33520+39366*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (v h)) % 2 = 0 := by rw [h16]; omega
  have h17 : run 17 (Y (v h)) = 16760+19683*h := by rw [run,h16]; unfold F; split <;> omega
  exact ⟨h17, by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16] <;> rfl⟩

theorem transfer {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (h : Nat) :
    P C (v h) → P C (u h) := by
  have along (k n : Nat) : C n ↔ C (run k n) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (stable _)
  intro pv hx
  have cx := (along 3 _).mp hx
  rw [(X3 h).1, ← (X17 h).1] at cx
  have cy := (along 17 _).mp (pv ((along 17 _).mpr cx))
  rw [(Y17 h).1, ← (Y3 h).1] at cy
  exact (along 3 _).mpr cy
end NoRenewal65
