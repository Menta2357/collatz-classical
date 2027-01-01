import TernaryReduction

namespace ShortBase701
open Nexo701 TernaryBridge
def shift (s : Nat) := 768*s-117

variable {C : Nat → Prop}
private theorem along (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) : C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

-- OO
theorem X2 (h : Nat) : run 2 (X (32768*(1+h)-1)) = 221183+221184*h ∧ trace 2 (X (32768*(1+h)-1)) = [1,1] := by
  have h0 : run 0 (X (32768*(1+h)-1))=98303+98304*h := by unfold run X; omega
  have p0 : run 0 (X (32768*(1+h)-1)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (X (32768*(1+h)-1))=147455+147456*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (32768*(1+h)-1)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (X (32768*(1+h)-1))=221183+221184*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem X10 (h : Nat) : run 10 (X (shift (32768*(1+h))-1)) = 221183+221184*h ∧ trace 10 (X (shift (32768*(1+h))-1)) = [0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (32768*(1+h))-1))=75497120+75497472*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (32768*(1+h))-1))=37748560+37748736*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (32768*(1+h))-1))=18874280+18874368*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (32768*(1+h))-1))=9437140+9437184*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (32768*(1+h))-1))=4718570+4718592*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (32768*(1+h))-1))=2359285+2359296*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (32768*(1+h))-1))=3538928+3538944*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (32768*(1+h))-1))=1769464+1769472*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (32768*(1+h))-1))=884732+884736*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (32768*(1+h))-1))=442366+442368*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (32768*(1+h))-1))=221183+221184*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOOEO
theorem Y15 (h : Nat) : run 15 (Y (32768*(1+h)-1)) = 1594316+1594323*h ∧ trace 15 (Y (32768*(1+h)-1)) = [1,0,1,1,0,1,1,0,1,1,0,1,1,0,1] := by
  have h0 : run 0 (Y (32768*(1+h)-1))=884729+884736*h := by unfold run Y; omega
  have p0 : run 0 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h0]; omega
  have h1 : run 1 (Y (32768*(1+h)-1))=1327094+1327104*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (32768*(1+h)-1)) % 2 = 0 := by rw [h1]; omega
  have h2 : run 2 (Y (32768*(1+h)-1))=663547+663552*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h2]; omega
  have h3 : run 3 (Y (32768*(1+h)-1))=995321+995328*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (32768*(1+h)-1))=1492982+1492992*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (32768*(1+h)-1)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (32768*(1+h)-1))=746491+746496*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h5]; omega
  have h6 : run 6 (Y (32768*(1+h)-1))=1119737+1119744*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (32768*(1+h)-1))=1679606+1679616*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (32768*(1+h)-1)) % 2 = 0 := by rw [h7]; omega
  have h8 : run 8 (Y (32768*(1+h)-1))=839803+839808*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h8]; omega
  have h9 : run 9 (Y (32768*(1+h)-1))=1259705+1259712*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h9]; omega
  have h10 : run 10 (Y (32768*(1+h)-1))=1889558+1889568*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (32768*(1+h)-1)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (32768*(1+h)-1))=944779+944784*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (32768*(1+h)-1))=1417169+1417176*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (32768*(1+h)-1))=2125754+2125764*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (32768*(1+h)-1)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (32768*(1+h)-1))=1062877+1062882*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (32768*(1+h)-1)) % 2 = 1 := by rw [h14]; omega
  have h15 : run 15 (Y (32768*(1+h)-1))=1594316+1594323*h := by rw [run,h14]; unfold F; split <;> omega
  exact ⟨h15,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOOEE
theorem Y23 (h : Nat) : run 23 (Y (shift (32768*(1+h))-1)) = 1594316+1594323*h ∧ trace 23 (Y (shift (32768*(1+h))-1)) = [0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0,0] := by
  have h0 : run 0 (Y (shift (32768*(1+h))-1))=679474082+679477248*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (32768*(1+h))-1))=339737041+339738624*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (32768*(1+h))-1))=509605562+509607936*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (32768*(1+h))-1))=254802781+254803968*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (32768*(1+h))-1))=382204172+382205952*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (32768*(1+h))-1))=191102086+191102976*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (32768*(1+h))-1))=95551043+95551488*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (32768*(1+h))-1))=143326565+143327232*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (32768*(1+h))-1))=214989848+214990848*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (32768*(1+h))-1))=107494924+107495424*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (32768*(1+h))-1))=53747462+53747712*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (32768*(1+h))-1))=26873731+26873856*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (32768*(1+h))-1))=40310597+40310784*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (32768*(1+h))-1))=60465896+60466176*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (32768*(1+h))-1))=30232948+30233088*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (32768*(1+h))-1))=15116474+15116544*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (32768*(1+h))-1))=7558237+7558272*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (32768*(1+h))-1))=11337356+11337408*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (32768*(1+h))-1))=5668678+5668704*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (32768*(1+h))-1))=2834339+2834352*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (32768*(1+h))-1))=4251509+4251528*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (32768*(1+h))-1)) % 2 = 1 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (32768*(1+h))-1))=6377264+6377292*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h21]; omega
  have h22 : run 22 (Y (shift (32768*(1+h))-1))=3188632+3188646*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (shift (32768*(1+h))-1)) % 2 = 0 := by rw [h22]; omega
  have h23 : run 23 (Y (shift (32768*(1+h))-1))=1594316+1594323*h := by rw [run,h22]; unfold F; split <;> omega
  exact ⟨h23,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22] <;> rfl⟩

theorem bridge (stable : ∀ n, C n ↔ C (F n)) (s : Nat) (hs : 0<s) (long : 32768 ∣ s) :
    P C (s-1) ↔ P C (shift s-1) := by
  obtain ⟨k,rfl⟩ := long
  cases k with
  | zero => simp at hs
  | succ h =>
    have e : h+1=1+h := by omega
    rw [e]
    have hx := (X2 h).1.trans (X10 h).1.symm
    have hy := (Y15 h).1.trans (Y23 h).1.symm
    unfold P
    rw [along stable 2 (X _),along stable 15 (Y _),hx,hy]
    rw [← along stable 10 _, ← along stable 23 _]

def Base0 (C : Nat → Prop) := ∀ w, ¬3 ∣ (w+1) → ¬32768 ∣ (w+1) → P C w
def Base65 (C : Nat → Prop) := ∀ w, w%81=65 → ¬32768 ∣ (w+1) → P C w

private theorem useRow {u v L wx wy} (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C)
    (cc : C (X u) → C (9*u+8)) (row : SevenBridges74.Bridge u v L wx wy)
    (short : ¬64 ∣ (v+1)) : P C u :=
  SevenBridges74.conditional row stable (base v row.2.2.2.2 (by omega)) cc

private theorem branch29 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (u : Nat)
    (branch : u%81=29) (cc : C (X u) → C (9*u+8)) : P C u := by
  have first (hg : u%243=29 ∨ u%243=110) : P C u := by
    let k := u/81
    have eq : 29+81*k=u := by dsimp [k]; omega
    obtain ⟨rr,rg,_⟩ := TernaryFamilies.rank9 k
    rw [eq] at rg
    have nz := rr.mpr (rg.mpr hg)
    have hx := (TernaryFamilies.X9 k).1
    have hy := (TernaryFamilies.Y9 k).1
    rw [eq] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  rcases ElevenBridges29.coverage u branch with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
  · exact first hg
  · have row := ElevenBridges29.row677 (u/2187)
    have eq : 677+2187*(u/2187)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row1406 (u/2187)
    have eq : 1406+2187*(u/2187)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row2135 (u/6561)
    have eq : 2135+6561*(u/6561)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row6509 (u/6561)
    have eq : 6509+6561*(u/6561)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row4322 (u/19683)
    have eq : 4322+19683*(u/19683)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row10883 (u/19683)
    have eq : 10883+19683*(u/19683)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row17444 (u/59049)
    have eq : 17444+59049*(u/59049)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row56810 (u/59049)
    have eq : 56810+59049*(u/59049)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row37127 (u/59049)
    have eq : 37127+59049*(u/59049)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row191 (u/729)
    have eq : 191+729*(u/729)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)
  · have row := ElevenBridges29.row434 (u/729)
    have eq : 434+729*(u/729)=u := by omega
    rw [eq] at row
    exact useRow stable base cc row (by omega)

private theorem branch74 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (u : Nat)
    (branch : u%81=74) (cc : C (X u) → C (9*u+8)) : P C u := by
  have first (hg : u%243=74 ∨ u%243=155) : P C u := by
    let k := u/81
    have eq : 74+81*k=u := by dsimp [k]; omega
    obtain ⟨rr,rg,_⟩ := TernaryFamilies.rank11 k
    rw [eq] at rg
    have nz := rr.mpr (rg.mpr hg)
    have hx := (TernaryFamilies.X11 k).1
    have hy := (TernaryFamilies.Y11 k).1
    rw [eq] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  rcases EightBridges74.coverage u branch with old | new₁ | new₂
  · rcases old with hg | hg | hg | hg | hg | hg | hg | hg | hg
    · exact first (Or.inl hg)
    · exact first (Or.inr hg)
    · have row := SevenBridges74.row236 (u/2187)
      have eq : 236+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := SevenBridges74.row479 (u/2187)
      have eq : 479+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := SevenBridges74.row965 (u/2187)
      have eq : 965+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := SevenBridges74.row1208 (u/2187)
      have eq : 1208+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := SevenBridges74.row1451 (u/2187)
      have eq : 1451+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := SevenBridges74.row1937 (u/2187)
      have eq : 1937+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := SevenBridges74.row2180 (u/2187)
      have eq : 2180+2187*(u/2187)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
  · rcases new₁ with hg | hg | hg
    · have row := EightBridges74.row722 (u/6561)
      have eq : 722+6561*(u/6561)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := EightBridges74.row2909 (u/6561)
      have eq : 2909+6561*(u/6561)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := EightBridges74.row5096 (u/6561)
      have eq : 5096+6561*(u/6561)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
  · rcases new₂ with hg | hg | hg | hg | hg
    · have row := EightBridges74.row3881 (u/6561)
      have eq : 3881+6561*(u/6561)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := EightBridges74.row6068 (u/6561)
      have eq : 6068+6561*(u/6561)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := EightBridges74.row1694 (u/19683)
      have eq : 1694+19683*(u/19683)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := EightBridges74.row8255 (u/19683)
      have eq : 8255+19683*(u/19683)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)
    · have row := EightBridges74.row14816 (u/19683)
      have eq : 14816+19683*(u/19683)=u := by omega
      rw [eq] at row
      exact useRow stable base cc row (by omega)

open TernaryReduction in
private theorem shortOne (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C)
    (b65 : Base65 C) (u D : Nat) (hu : u+1=3*D) (hd : ¬3 ∣ D)
    (short : ¬32768 ∣ (u+1)) (cc : C (X u) → C (9*u+8)) : P C u := by
  have casesD : D%9=2 ∨ D%9=8 ∨ D%9=5 ∨ D%27=4 ∨ D%27=13 ∨ D%27=1 ∨ D%27=19 ∨ D%27=7 ∨ D%27=16 ∨ u%81=29 ∨ u%81=65 ∨ u%81=74 := by clear short; omega
  rcases casesD with h | h | h | h | h | h | h | h | h | h | h | h
  · have e : 5+27*(D/9)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row9_2 (D/9)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 23+27*(D/9)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row9_8 (D/9)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 14+27*(D/9)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row9_5 (D/9)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 11+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_4 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 38+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_13 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 2+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_1 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 56+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_19 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 20+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_7 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · have e : 47+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_16 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega)) cc
  · exact branch29 stable base u h cc
  · exact b65 u h short
  · exact branch74 stable base u h cc

private theorem shiftedCut (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (s : Nat) (hs : 0<s) :
    C (X (shift s-1)) → C (9*(shift s-1)+8) := by
  let S := shift s
  have eq : S=768*s-117 := rfl
  let w := 192*s-30
  have ew : w+1=(S+1)/4 := by dsimp [w]; omega
  obtain ⟨_,hm⟩ | ⟨_,v,hv,nz,hl,hr⟩ := TernaryBridge.cuts S (by omega) (by omega)
  · omega
  · have ex : X (shift s-1)=3*S-1 := by change X (S-1)=_; unfold X; omega
    have ey : 9*(shift s-1)+8=3*(3*S-1)+2 := by change 9*(S-1)+8=_; omega
    rw [ex,ey,along stable 2 (3*S-1),along stable 2 (3*(3*S-1)+2),hl,hr]
    apply base v (by omega)
    dsimp [w] at ew
    omega

theorem zero (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (b65 : Base65 C)
    (u : Nat) (nz : ¬3 ∣ (u+1)) : P C u := by
  by_cases lg : 32768 ∣ (u+1)
  · apply (bridge stable (u+1) (by omega) lg).mpr
    apply shortOne stable base b65 _ (256*(u+1)-39) <;> first
      | exact shiftedCut stable base _ (by omega)
      | omega
      | unfold shift; omega
  · exact base u nz lg

set_option maxHeartbeats 2400000 in
theorem long65 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (b65 : Base65 C)
    (u : Nat) (gu : u%81=65) (lg : 32768 ∣ (u+1)) : P C u := by
  let s := u+1
  let K := 256*(s/3)-13
  have hs : 0<s := by dsimp [s]; omega
  have ds : s=3*(s/3) ∧ (s/3)%27=22 := by dsimp [s]; clear lg; omega
  have hK : shift s=9*K ∧ K%9=3 ∧ K%4=3 := by dsimp only [shift,K]; clear lg gu; omega
  have hp : shift s-1+1=9*K := by dsimp [shift] at *; omega
  have he : shift s-1+1=3^(1+2)*(K/3) := by omega
  obtain ⟨v,hv,_,hx,hy⟩ := TernaryReduction.reserveDrop 1 (K/3) (shift s-1) (by omega) he
  have ev : v+1=8*K := by omega
  have cc : C (X v) → C (9*v+8) := by
    obtain ⟨px,py,_,_⟩ := TernaryReduction.cutPrefix v 3 K (by omega) (by omega)
    obtain ⟨_,hm⟩ | ⟨hz,_⟩ := TernaryBridge.cuts (27*K) (by omega) (by omega)
    · have eq : 3^(3+1)*K-1=3*(27*K)-1 := by omega
      rw [← eq] at hm
      intro h
      have c := (along stable 3 _).mp h
      rw [px] at c
      have c' := (along stable 2 _).mp c
      rw [hm] at c'
      apply (along stable 3 _).mpr
      rw [py]
      exact (along stable 2 _).mpr c'
    · omega
  have pv := shortOne stable base b65 v (8*(K/3)) (by omega) (by omega) (by omega) cc
  exact (bridge stable s hs lg).mpr (TernaryFamilies.transfer stable hx hy pv (shiftedCut stable base s hs))

theorem structural (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (b65 : Base65 C) :
    ∀ u, P C u := by
  apply TernaryReduction.structural stable (zero stable base b65)
  intro u gu
  by_cases lg : 32768 ∣ (u+1)
  · exact long65 stable base b65 u gu lg
  · exact b65 u gu lg
end ShortBase701
