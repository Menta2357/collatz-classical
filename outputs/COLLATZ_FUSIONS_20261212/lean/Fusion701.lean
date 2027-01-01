import ShortBase701
namespace Fusion701
open Nexo701 TernaryBridge
open ShortBase701 (shift)
variable {C : Nat → Prop}
private theorem along (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) : C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

def Base0 (C : Nat → Prop) := ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w
def Base65 (C : Nat → Prop) := ∀ w, w%81=65 → ¬4096 ∣ (w+1) → P C w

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
    (short : ¬4096 ∣ (u+1)) (cc : C (X u) → C (9*u+8)) : P C u := by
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


-- OO
theorem r14w5X (h : Nat) : run 2 (X ((81920+131072*h)-1))=552959+884736*h ∧ trace 2 (X ((81920+131072*h)-1))=[1,1] := by
  have h0 : run 0 (X ((81920+131072*h)-1))=245759+393216*h := by unfold run X; omega
  have p0 : run 0 (X ((81920+131072*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X ((81920+131072*h)-1))=368639+589824*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X ((81920+131072*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X ((81920+131072*h)-1))=552959+884736*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem r14w5XS (h : Nat) : run 10 (X (shift (81920+131072*h)-1))=552959+884736*h ∧ trace 10 (X (shift (81920+131072*h)-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (81920+131072*h)-1))=188743328+301989888*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (81920+131072*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (81920+131072*h)-1))=94371664+150994944*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (81920+131072*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (81920+131072*h)-1))=47185832+75497472*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (81920+131072*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (81920+131072*h)-1))=23592916+37748736*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (81920+131072*h)-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (81920+131072*h)-1))=11796458+18874368*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (81920+131072*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (81920+131072*h)-1))=5898229+9437184*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (81920+131072*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (81920+131072*h)-1))=8847344+14155776*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (81920+131072*h)-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (81920+131072*h)-1))=4423672+7077888*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (81920+131072*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (81920+131072*h)-1))=2211836+3538944*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (81920+131072*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (81920+131072*h)-1))=1105918+1769472*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (81920+131072*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (81920+131072*h)-1))=552959+884736*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOOEEEE
theorem r14w5Y (h : Nat) : run 17 (Y ((81920+131072*h)-1))=332150+531441*h ∧ trace 17 (Y ((81920+131072*h)-1))=[1,0,1,1,0,1,1,0,1,1,0,1,1,0,0,0,0] := by
  have h0 : run 0 (Y ((81920+131072*h)-1))=2211833+3538944*h := by unfold run Y; omega
  have p0 : run 0 (Y ((81920+131072*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y ((81920+131072*h)-1))=3317750+5308416*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y ((81920+131072*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y ((81920+131072*h)-1))=1658875+2654208*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y ((81920+131072*h)-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y ((81920+131072*h)-1))=2488313+3981312*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y ((81920+131072*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y ((81920+131072*h)-1))=3732470+5971968*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y ((81920+131072*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y ((81920+131072*h)-1))=1866235+2985984*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y ((81920+131072*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y ((81920+131072*h)-1))=2799353+4478976*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y ((81920+131072*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y ((81920+131072*h)-1))=4199030+6718464*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y ((81920+131072*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y ((81920+131072*h)-1))=2099515+3359232*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y ((81920+131072*h)-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y ((81920+131072*h)-1))=3149273+5038848*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y ((81920+131072*h)-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y ((81920+131072*h)-1))=4723910+7558272*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y ((81920+131072*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y ((81920+131072*h)-1))=2361955+3779136*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y ((81920+131072*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y ((81920+131072*h)-1))=3542933+5668704*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y ((81920+131072*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y ((81920+131072*h)-1))=5314400+8503056*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y ((81920+131072*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y ((81920+131072*h)-1))=2657200+4251528*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y ((81920+131072*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y ((81920+131072*h)-1))=1328600+2125764*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y ((81920+131072*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y ((81920+131072*h)-1))=664300+1062882*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y ((81920+131072*h)-1))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y ((81920+131072*h)-1))=332150+531441*h := by rw [run,h16]; unfold F; split <;> omega
  exact ⟨h17,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOOEOEO
theorem r14w5YS (h : Nat) : run 25 (Y (shift (81920+131072*h)-1))=8968052+14348907*h ∧ trace 25 (Y (shift (81920+131072*h)-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0,1,0,1] := by
  have h0 : run 0 (Y (shift (81920+131072*h)-1))=1698689954+2717908992*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (81920+131072*h)-1))=849344977+1358954496*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (81920+131072*h)-1))=1274017466+2038431744*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (81920+131072*h)-1))=637008733+1019215872*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (81920+131072*h)-1))=955513100+1528823808*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (81920+131072*h)-1))=477756550+764411904*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (81920+131072*h)-1))=238878275+382205952*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (81920+131072*h)-1))=358317413+573308928*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (81920+131072*h)-1))=537476120+859963392*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (81920+131072*h)-1))=268738060+429981696*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (81920+131072*h)-1))=134369030+214990848*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (81920+131072*h)-1))=67184515+107495424*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (81920+131072*h)-1))=100776773+161243136*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (81920+131072*h)-1))=151165160+241864704*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (81920+131072*h)-1))=75582580+120932352*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (81920+131072*h)-1))=37791290+60466176*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (81920+131072*h)-1))=18895645+30233088*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (81920+131072*h)-1))=28343468+45349632*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (81920+131072*h)-1))=14171734+22674816*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (81920+131072*h)-1))=7085867+11337408*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (81920+131072*h)-1))=10628801+17006112*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (81920+131072*h)-1))=15943202+25509168*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (shift (81920+131072*h)-1))=7971601+12754584*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h22]; omega
  have h23 : run 23 (Y (shift (81920+131072*h)-1))=11957402+19131876*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (Y (shift (81920+131072*h)-1))%2=0 := by rw [h23]; omega
  have h24 : run 24 (Y (shift (81920+131072*h)-1))=5978701+9565938*h := by rw [run,h23]; unfold F; split <;> omega
  have p24 : run 24 (Y (shift (81920+131072*h)-1))%2=1 := by rw [h24]; omega
  have h25 : run 25 (Y (shift (81920+131072*h)-1))=8968052+14348907*h := by rw [run,h24]; unfold F; split <;> omega
  exact ⟨h25,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24] <;> rfl⟩

-- OEEOOOEOOOEEEOOOOEEEO
theorem r14w5Known (h : Nat) : run 21 (X (11796457+18874368*h))=8968052+14348907*h ∧ trace 21 (X (11796457+18874368*h))=[1,0,0,1,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,0,1] := by
  have h0 : run 0 (X (11796457+18874368*h))=35389373+56623104*h := by unfold run X; omega
  have p0 : run 0 (X (11796457+18874368*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (11796457+18874368*h))=53084060+84934656*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (11796457+18874368*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (11796457+18874368*h))=26542030+42467328*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (11796457+18874368*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (11796457+18874368*h))=13271015+21233664*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (11796457+18874368*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (X (11796457+18874368*h))=19906523+31850496*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (11796457+18874368*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (11796457+18874368*h))=29859785+47775744*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (11796457+18874368*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (11796457+18874368*h))=44789678+71663616*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (11796457+18874368*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (11796457+18874368*h))=22394839+35831808*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (11796457+18874368*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (11796457+18874368*h))=33592259+53747712*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (11796457+18874368*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (11796457+18874368*h))=50388389+80621568*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (11796457+18874368*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (11796457+18874368*h))=75582584+120932352*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (11796457+18874368*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (X (11796457+18874368*h))=37791292+60466176*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (11796457+18874368*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (11796457+18874368*h))=18895646+30233088*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (11796457+18874368*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (X (11796457+18874368*h))=9447823+15116544*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (11796457+18874368*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (11796457+18874368*h))=14171735+22674816*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (11796457+18874368*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (11796457+18874368*h))=21257603+34012224*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (11796457+18874368*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (11796457+18874368*h))=31886405+51018336*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (11796457+18874368*h))%2=1 := by rw [h16]; omega
  have h17 : run 17 (X (11796457+18874368*h))=47829608+76527504*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (11796457+18874368*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (11796457+18874368*h))=23914804+38263752*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (11796457+18874368*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (11796457+18874368*h))=11957402+19131876*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (11796457+18874368*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (X (11796457+18874368*h))=5978701+9565938*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (X (11796457+18874368*h))%2=1 := by rw [h20]; omega
  have h21 : run 21 (X (11796457+18874368*h))=8968052+14348907*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨h21,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

-- OOOEOOEOEEOEEEEEEEEEE
theorem r14w5Unknown (h : Nat) : run 21 (Y (11796457+18874368*h))=332150+531441*h ∧ trace 21 (Y (11796457+18874368*h))=[1,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0] := by
  have h0 : run 0 (Y (11796457+18874368*h))=318504359+509607936*h := by unfold run Y; omega
  have p0 : run 0 (Y (11796457+18874368*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (11796457+18874368*h))=477756539+764411904*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (11796457+18874368*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (11796457+18874368*h))=716634809+1146617856*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (11796457+18874368*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (11796457+18874368*h))=1074952214+1719926784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (11796457+18874368*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (Y (11796457+18874368*h))=537476107+859963392*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (11796457+18874368*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (Y (11796457+18874368*h))=806214161+1289945088*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (11796457+18874368*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (11796457+18874368*h))=1209321242+1934917632*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (11796457+18874368*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (11796457+18874368*h))=604660621+967458816*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (11796457+18874368*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (11796457+18874368*h))=906990932+1451188224*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (11796457+18874368*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (11796457+18874368*h))=453495466+725594112*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (11796457+18874368*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (11796457+18874368*h))=226747733+362797056*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (11796457+18874368*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (11796457+18874368*h))=340121600+544195584*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (11796457+18874368*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (11796457+18874368*h))=170060800+272097792*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (11796457+18874368*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (11796457+18874368*h))=85030400+136048896*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (11796457+18874368*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (11796457+18874368*h))=42515200+68024448*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (11796457+18874368*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (11796457+18874368*h))=21257600+34012224*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (11796457+18874368*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (11796457+18874368*h))=10628800+17006112*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (11796457+18874368*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (11796457+18874368*h))=5314400+8503056*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (11796457+18874368*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (11796457+18874368*h))=2657200+4251528*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (11796457+18874368*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (11796457+18874368*h))=1328600+2125764*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (11796457+18874368*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (Y (11796457+18874368*h))=664300+1062882*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (11796457+18874368*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (Y (11796457+18874368*h))=332150+531441*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨h21,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

theorem r14w5Source (h : Nat) : X (11796457+18874368*h)=35389373+56623104*h ∧ X (11796457+18874368*h)%9=5 ∧ ¬3 ∣ ((11796457+18874368*h)+1) ∧ ((11796457+18874368*h)+1)%4=2 := by unfold X; omega

theorem r14w5 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (h : Nat) (ps : P C (shift (81920+131072*h)-1)) : P C ((81920+131072*h)-1) := by
  intro hx
  have c := (along stable 2 _).mp hx
  rw [(r14w5X h).1, ← (r14w5XS h).1] at c
  have known := (along stable 25 _).mp (ps ((along stable 10 _).mpr c))
  rw [(r14w5YS h).1] at known
  apply (along stable 17 _).mpr
  rw [(r14w5Y h).1]
  rw [← (r14w5Known h).1] at known
  have pv := base (11796457+18874368*h) (by omega) (by omega)
  have result := (along stable 21 _).mp (pv ((along stable 21 _).mpr known))
  rwa [(r14w5Unknown h).1] at result

-- OO
theorem r14w1X (h : Nat) : run 2 (X ((16384+131072*h)-1))=110591+884736*h ∧ trace 2 (X ((16384+131072*h)-1))=[1,1] := by
  have h0 : run 0 (X ((16384+131072*h)-1))=49151+393216*h := by unfold run X; omega
  have p0 : run 0 (X ((16384+131072*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X ((16384+131072*h)-1))=73727+589824*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X ((16384+131072*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X ((16384+131072*h)-1))=110591+884736*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem r14w1XS (h : Nat) : run 10 (X (shift (16384+131072*h)-1))=110591+884736*h ∧ trace 10 (X (shift (16384+131072*h)-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (16384+131072*h)-1))=37748384+301989888*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (16384+131072*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (16384+131072*h)-1))=18874192+150994944*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (16384+131072*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (16384+131072*h)-1))=9437096+75497472*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (16384+131072*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (16384+131072*h)-1))=4718548+37748736*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (16384+131072*h)-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (16384+131072*h)-1))=2359274+18874368*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (16384+131072*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (16384+131072*h)-1))=1179637+9437184*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (16384+131072*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (16384+131072*h)-1))=1769456+14155776*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (16384+131072*h)-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (16384+131072*h)-1))=884728+7077888*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (16384+131072*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (16384+131072*h)-1))=442364+3538944*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (16384+131072*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (16384+131072*h)-1))=221182+1769472*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (16384+131072*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (16384+131072*h)-1))=110591+884736*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOOEEEO
theorem r14w1Y (h : Nat) : run 17 (Y ((16384+131072*h)-1))=199289+1594323*h ∧ trace 17 (Y ((16384+131072*h)-1))=[1,0,1,1,0,1,1,0,1,1,0,1,1,0,0,0,1] := by
  have h0 : run 0 (Y ((16384+131072*h)-1))=442361+3538944*h := by unfold run Y; omega
  have p0 : run 0 (Y ((16384+131072*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y ((16384+131072*h)-1))=663542+5308416*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y ((16384+131072*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y ((16384+131072*h)-1))=331771+2654208*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y ((16384+131072*h)-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y ((16384+131072*h)-1))=497657+3981312*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y ((16384+131072*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y ((16384+131072*h)-1))=746486+5971968*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y ((16384+131072*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y ((16384+131072*h)-1))=373243+2985984*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y ((16384+131072*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y ((16384+131072*h)-1))=559865+4478976*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y ((16384+131072*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y ((16384+131072*h)-1))=839798+6718464*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y ((16384+131072*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y ((16384+131072*h)-1))=419899+3359232*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y ((16384+131072*h)-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y ((16384+131072*h)-1))=629849+5038848*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y ((16384+131072*h)-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y ((16384+131072*h)-1))=944774+7558272*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y ((16384+131072*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y ((16384+131072*h)-1))=472387+3779136*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y ((16384+131072*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y ((16384+131072*h)-1))=708581+5668704*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y ((16384+131072*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y ((16384+131072*h)-1))=1062872+8503056*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y ((16384+131072*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y ((16384+131072*h)-1))=531436+4251528*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y ((16384+131072*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y ((16384+131072*h)-1))=265718+2125764*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y ((16384+131072*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y ((16384+131072*h)-1))=132859+1062882*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y ((16384+131072*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y ((16384+131072*h)-1))=199289+1594323*h := by rw [run,h16]; unfold F; split <;> omega
  exact ⟨h17,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOOEOEE
theorem r14w1YS (h : Nat) : run 25 (Y (shift (16384+131072*h)-1))=597866+4782969*h ∧ trace 25 (Y (shift (16384+131072*h)-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0,1,0,0] := by
  have h0 : run 0 (Y (shift (16384+131072*h)-1))=339735458+2717908992*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (16384+131072*h)-1))=169867729+1358954496*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (16384+131072*h)-1))=254801594+2038431744*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (16384+131072*h)-1))=127400797+1019215872*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (16384+131072*h)-1))=191101196+1528823808*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (16384+131072*h)-1))=95550598+764411904*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (16384+131072*h)-1))=47775299+382205952*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (16384+131072*h)-1))=71662949+573308928*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (16384+131072*h)-1))=107494424+859963392*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (16384+131072*h)-1))=53747212+429981696*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (16384+131072*h)-1))=26873606+214990848*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (16384+131072*h)-1))=13436803+107495424*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (16384+131072*h)-1))=20155205+161243136*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (16384+131072*h)-1))=30232808+241864704*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (16384+131072*h)-1))=15116404+120932352*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (16384+131072*h)-1))=7558202+60466176*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (16384+131072*h)-1))=3779101+30233088*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (16384+131072*h)-1))=5668652+45349632*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (16384+131072*h)-1))=2834326+22674816*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (16384+131072*h)-1))=1417163+11337408*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (16384+131072*h)-1))=2125745+17006112*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (16384+131072*h)-1))=3188618+25509168*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (shift (16384+131072*h)-1))=1594309+12754584*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (shift (16384+131072*h)-1))%2=1 := by rw [h22]; omega
  have h23 : run 23 (Y (shift (16384+131072*h)-1))=2391464+19131876*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h23]; omega
  have h24 : run 24 (Y (shift (16384+131072*h)-1))=1195732+9565938*h := by rw [run,h23]; unfold F; split <;> omega
  have p24 : run 24 (Y (shift (16384+131072*h)-1))%2=0 := by rw [h24]; omega
  have h25 : run 25 (Y (shift (16384+131072*h)-1))=597866+4782969*h := by rw [run,h24]; unfold F; split <;> omega
  exact ⟨h25,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24] <;> rfl⟩

-- OEEOOOEOOOEEEOOOOEEEE
theorem r14w1Known (h : Nat) : run 21 (X (2359273+18874368*h))=597866+4782969*h ∧ trace 21 (X (2359273+18874368*h))=[1,0,0,1,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,0,0] := by
  have h0 : run 0 (X (2359273+18874368*h))=7077821+56623104*h := by unfold run X; omega
  have p0 : run 0 (X (2359273+18874368*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (2359273+18874368*h))=10616732+84934656*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (2359273+18874368*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (2359273+18874368*h))=5308366+42467328*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (2359273+18874368*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (2359273+18874368*h))=2654183+21233664*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (2359273+18874368*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (X (2359273+18874368*h))=3981275+31850496*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (2359273+18874368*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (2359273+18874368*h))=5971913+47775744*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (2359273+18874368*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (2359273+18874368*h))=8957870+71663616*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (2359273+18874368*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (2359273+18874368*h))=4478935+35831808*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (2359273+18874368*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (2359273+18874368*h))=6718403+53747712*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (2359273+18874368*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (2359273+18874368*h))=10077605+80621568*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (2359273+18874368*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (2359273+18874368*h))=15116408+120932352*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (2359273+18874368*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (X (2359273+18874368*h))=7558204+60466176*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (2359273+18874368*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (2359273+18874368*h))=3779102+30233088*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (2359273+18874368*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (X (2359273+18874368*h))=1889551+15116544*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (2359273+18874368*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (2359273+18874368*h))=2834327+22674816*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (2359273+18874368*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (2359273+18874368*h))=4251491+34012224*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (2359273+18874368*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (2359273+18874368*h))=6377237+51018336*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (2359273+18874368*h))%2=1 := by rw [h16]; omega
  have h17 : run 17 (X (2359273+18874368*h))=9565856+76527504*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (2359273+18874368*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (2359273+18874368*h))=4782928+38263752*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (2359273+18874368*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (2359273+18874368*h))=2391464+19131876*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (2359273+18874368*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (X (2359273+18874368*h))=1195732+9565938*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (X (2359273+18874368*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (X (2359273+18874368*h))=597866+4782969*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨h21,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

-- OOOEOOEOEEOEEEEEEEEEO
theorem r14w1Unknown (h : Nat) : run 21 (Y (2359273+18874368*h))=199289+1594323*h ∧ trace 21 (Y (2359273+18874368*h))=[1,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,1] := by
  have h0 : run 0 (Y (2359273+18874368*h))=63700391+509607936*h := by unfold run Y; omega
  have p0 : run 0 (Y (2359273+18874368*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (2359273+18874368*h))=95550587+764411904*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (2359273+18874368*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (2359273+18874368*h))=143325881+1146617856*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (2359273+18874368*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (2359273+18874368*h))=214988822+1719926784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (2359273+18874368*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (Y (2359273+18874368*h))=107494411+859963392*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (2359273+18874368*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (Y (2359273+18874368*h))=161241617+1289945088*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (2359273+18874368*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (2359273+18874368*h))=241862426+1934917632*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (2359273+18874368*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (2359273+18874368*h))=120931213+967458816*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (2359273+18874368*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (2359273+18874368*h))=181396820+1451188224*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (2359273+18874368*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (2359273+18874368*h))=90698410+725594112*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (2359273+18874368*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (2359273+18874368*h))=45349205+362797056*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (2359273+18874368*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (2359273+18874368*h))=68023808+544195584*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (2359273+18874368*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (2359273+18874368*h))=34011904+272097792*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (2359273+18874368*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (2359273+18874368*h))=17005952+136048896*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (2359273+18874368*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (2359273+18874368*h))=8502976+68024448*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (2359273+18874368*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (2359273+18874368*h))=4251488+34012224*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (2359273+18874368*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (2359273+18874368*h))=2125744+17006112*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (2359273+18874368*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (2359273+18874368*h))=1062872+8503056*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (2359273+18874368*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (2359273+18874368*h))=531436+4251528*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (2359273+18874368*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (2359273+18874368*h))=265718+2125764*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (2359273+18874368*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (Y (2359273+18874368*h))=132859+1062882*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (2359273+18874368*h))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (2359273+18874368*h))=199289+1594323*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨h21,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

theorem r14w1Source (h : Nat) : X (2359273+18874368*h)=7077821+56623104*h ∧ X (2359273+18874368*h)%9=5 ∧ ¬3 ∣ ((2359273+18874368*h)+1) ∧ ((2359273+18874368*h)+1)%4=2 := by unfold X; omega

theorem r14w1 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (h : Nat) (ps : P C (shift (16384+131072*h)-1)) : P C ((16384+131072*h)-1) := by
  intro hx
  have c := (along stable 2 _).mp hx
  rw [(r14w1X h).1, ← (r14w1XS h).1] at c
  have known := (along stable 25 _).mp (ps ((along stable 10 _).mpr c))
  rw [(r14w1YS h).1] at known
  apply (along stable 17 _).mpr
  rw [(r14w1Y h).1]
  rw [← (r14w1Known h).1] at known
  have pv := base (2359273+18874368*h) (by omega) (by omega)
  have result := (along stable 21 _).mp (pv ((along stable 21 _).mpr known))
  rwa [(r14w1Unknown h).1] at result

-- OO
theorem r14w3X (h : Nat) : run 2 (X ((49152+65536*h)-1))=331775+442368*h ∧ trace 2 (X ((49152+65536*h)-1))=[1,1] := by
  have h0 : run 0 (X ((49152+65536*h)-1))=147455+196608*h := by unfold run X; omega
  have p0 : run 0 (X ((49152+65536*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X ((49152+65536*h)-1))=221183+294912*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X ((49152+65536*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X ((49152+65536*h)-1))=331775+442368*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem r14w3XS (h : Nat) : run 10 (X (shift (49152+65536*h)-1))=331775+442368*h ∧ trace 10 (X (shift (49152+65536*h)-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (49152+65536*h)-1))=113245856+150994944*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (49152+65536*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (49152+65536*h)-1))=56622928+75497472*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (49152+65536*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (49152+65536*h)-1))=28311464+37748736*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (49152+65536*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (49152+65536*h)-1))=14155732+18874368*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (49152+65536*h)-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (49152+65536*h)-1))=7077866+9437184*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (49152+65536*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (49152+65536*h)-1))=3538933+4718592*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (49152+65536*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (49152+65536*h)-1))=5308400+7077888*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (49152+65536*h)-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (49152+65536*h)-1))=2654200+3538944*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (49152+65536*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (49152+65536*h)-1))=1327100+1769472*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (49152+65536*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (49152+65536*h)-1))=663550+884736*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (49152+65536*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (49152+65536*h)-1))=331775+442368*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOOEEO
theorem r14w3Y (h : Nat) : run 16 (Y ((49152+65536*h)-1))=1195739+1594323*h ∧ trace 16 (Y ((49152+65536*h)-1))=[1,0,1,1,0,1,1,0,1,1,0,1,1,0,0,1] := by
  have h0 : run 0 (Y ((49152+65536*h)-1))=1327097+1769472*h := by unfold run Y; omega
  have p0 : run 0 (Y ((49152+65536*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y ((49152+65536*h)-1))=1990646+2654208*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y ((49152+65536*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y ((49152+65536*h)-1))=995323+1327104*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y ((49152+65536*h)-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y ((49152+65536*h)-1))=1492985+1990656*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y ((49152+65536*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y ((49152+65536*h)-1))=2239478+2985984*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y ((49152+65536*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y ((49152+65536*h)-1))=1119739+1492992*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y ((49152+65536*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y ((49152+65536*h)-1))=1679609+2239488*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y ((49152+65536*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y ((49152+65536*h)-1))=2519414+3359232*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y ((49152+65536*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y ((49152+65536*h)-1))=1259707+1679616*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y ((49152+65536*h)-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y ((49152+65536*h)-1))=1889561+2519424*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y ((49152+65536*h)-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y ((49152+65536*h)-1))=2834342+3779136*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y ((49152+65536*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y ((49152+65536*h)-1))=1417171+1889568*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y ((49152+65536*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y ((49152+65536*h)-1))=2125757+2834352*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y ((49152+65536*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y ((49152+65536*h)-1))=3188636+4251528*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y ((49152+65536*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y ((49152+65536*h)-1))=1594318+2125764*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y ((49152+65536*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y ((49152+65536*h)-1))=797159+1062882*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y ((49152+65536*h)-1))%2=1 := by rw [h15]; omega
  have h16 : run 16 (Y ((49152+65536*h)-1))=1195739+1594323*h := by rw [run,h15]; unfold F; split <;> omega
  exact ⟨h16,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOOEOO
theorem r14w3YS (h : Nat) : run 24 (Y (shift (49152+65536*h)-1))=10761650+14348907*h ∧ trace 24 (Y (shift (49152+65536*h)-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1,0,1,1] := by
  have h0 : run 0 (Y (shift (49152+65536*h)-1))=1019212706+1358954496*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (49152+65536*h)-1))=509606353+679477248*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (49152+65536*h)-1))=764409530+1019215872*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (49152+65536*h)-1))=382204765+509607936*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (49152+65536*h)-1))=573307148+764411904*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (49152+65536*h)-1))=286653574+382205952*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (49152+65536*h)-1))=143326787+191102976*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (49152+65536*h)-1))=214990181+286654464*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (49152+65536*h)-1))=322485272+429981696*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (49152+65536*h)-1))=161242636+214990848*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (49152+65536*h)-1))=80621318+107495424*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (49152+65536*h)-1))=40310659+53747712*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (49152+65536*h)-1))=60465989+80621568*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (49152+65536*h)-1))=90698984+120932352*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (49152+65536*h)-1))=45349492+60466176*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (49152+65536*h)-1))=22674746+30233088*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (49152+65536*h)-1))=11337373+15116544*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (49152+65536*h)-1))=17006060+22674816*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (49152+65536*h)-1))=8503030+11337408*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (49152+65536*h)-1))=4251515+5668704*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (49152+65536*h)-1))=6377273+8503056*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (49152+65536*h)-1))=9565910+12754584*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (shift (49152+65536*h)-1))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (shift (49152+65536*h)-1))=4782955+6377292*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h22]; omega
  have h23 : run 23 (Y (shift (49152+65536*h)-1))=7174433+9565938*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (Y (shift (49152+65536*h)-1))%2=1 := by rw [h23]; omega
  have h24 : run 24 (Y (shift (49152+65536*h)-1))=10761650+14348907*h := by rw [run,h23]; unfold F; split <;> omega
  exact ⟨h24,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23] <;> rfl⟩

-- OEEOOOEOOOEEEOOOOEEO
theorem r14w3Known (h : Nat) : run 20 (X (7077865+9437184*h))=10761650+14348907*h ∧ trace 20 (X (7077865+9437184*h))=[1,0,0,1,1,1,0,1,1,1,0,0,0,1,1,1,1,0,0,1] := by
  have h0 : run 0 (X (7077865+9437184*h))=21233597+28311552*h := by unfold run X; omega
  have p0 : run 0 (X (7077865+9437184*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X (7077865+9437184*h))=31850396+42467328*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (7077865+9437184*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (7077865+9437184*h))=15925198+21233664*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (7077865+9437184*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (7077865+9437184*h))=7962599+10616832*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (7077865+9437184*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (X (7077865+9437184*h))=11943899+15925248*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (7077865+9437184*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (X (7077865+9437184*h))=17915849+23887872*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (7077865+9437184*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (7077865+9437184*h))=26873774+35831808*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (7077865+9437184*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (7077865+9437184*h))=13436887+17915904*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (7077865+9437184*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (7077865+9437184*h))=20155331+26873856*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (7077865+9437184*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (7077865+9437184*h))=30232997+40310784*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (7077865+9437184*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (7077865+9437184*h))=45349496+60466176*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (7077865+9437184*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (X (7077865+9437184*h))=22674748+30233088*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (7077865+9437184*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (7077865+9437184*h))=11337374+15116544*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (7077865+9437184*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (X (7077865+9437184*h))=5668687+7558272*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (7077865+9437184*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (7077865+9437184*h))=8503031+11337408*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (7077865+9437184*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (7077865+9437184*h))=12754547+17006112*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (7077865+9437184*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (7077865+9437184*h))=19131821+25509168*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (7077865+9437184*h))%2=1 := by rw [h16]; omega
  have h17 : run 17 (X (7077865+9437184*h))=28697732+38263752*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (7077865+9437184*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (7077865+9437184*h))=14348866+19131876*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (7077865+9437184*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (7077865+9437184*h))=7174433+9565938*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (7077865+9437184*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (X (7077865+9437184*h))=10761650+14348907*h := by rw [run,h19]; unfold F; split <;> omega
  exact ⟨h20,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19] <;> rfl⟩

-- OOOEOOEOEEOEEEEEEEEO
theorem r14w3Unknown (h : Nat) : run 20 (Y (7077865+9437184*h))=1195739+1594323*h ∧ trace 20 (Y (7077865+9437184*h))=[1,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1] := by
  have h0 : run 0 (Y (7077865+9437184*h))=191102375+254803968*h := by unfold run Y; omega
  have p0 : run 0 (Y (7077865+9437184*h))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y (7077865+9437184*h))=286653563+382205952*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (7077865+9437184*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (7077865+9437184*h))=429980345+573308928*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (7077865+9437184*h))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y (7077865+9437184*h))=644970518+859963392*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (7077865+9437184*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (Y (7077865+9437184*h))=322485259+429981696*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (7077865+9437184*h))%2=1 := by rw [h4]; omega
  have h5 : run 5 (Y (7077865+9437184*h))=483727889+644972544*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (7077865+9437184*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y (7077865+9437184*h))=725591834+967458816*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (7077865+9437184*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (7077865+9437184*h))=362795917+483729408*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (7077865+9437184*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (7077865+9437184*h))=544193876+725594112*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (7077865+9437184*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (7077865+9437184*h))=272096938+362797056*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (7077865+9437184*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (7077865+9437184*h))=136048469+181398528*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (7077865+9437184*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (7077865+9437184*h))=204072704+272097792*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (7077865+9437184*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (7077865+9437184*h))=102036352+136048896*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (7077865+9437184*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (7077865+9437184*h))=51018176+68024448*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (7077865+9437184*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (7077865+9437184*h))=25509088+34012224*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (7077865+9437184*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (7077865+9437184*h))=12754544+17006112*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (7077865+9437184*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (7077865+9437184*h))=6377272+8503056*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (7077865+9437184*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (7077865+9437184*h))=3188636+4251528*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (7077865+9437184*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (7077865+9437184*h))=1594318+2125764*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (7077865+9437184*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (7077865+9437184*h))=797159+1062882*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (7077865+9437184*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (7077865+9437184*h))=1195739+1594323*h := by rw [run,h19]; unfold F; split <;> omega
  exact ⟨h20,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19] <;> rfl⟩

theorem r14w3Source (h : Nat) : X (7077865+9437184*h)=21233597+28311552*h ∧ X (7077865+9437184*h)%9=5 ∧ ¬3 ∣ ((7077865+9437184*h)+1) ∧ ((7077865+9437184*h)+1)%4=2 := by unfold X; omega

theorem r14w3 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (h : Nat) (ps : P C (shift (49152+65536*h)-1)) : P C ((49152+65536*h)-1) := by
  intro hx
  have c := (along stable 2 _).mp hx
  rw [(r14w3X h).1, ← (r14w3XS h).1] at c
  have known := (along stable 24 _).mp (ps ((along stable 10 _).mpr c))
  rw [(r14w3YS h).1] at known
  apply (along stable 16 _).mpr
  rw [(r14w3Y h).1]
  rw [← (r14w3Known h).1] at known
  have pv := base (7077865+9437184*h) (by omega) (by omega)
  have result := (along stable 20 _).mp (pv ((along stable 20 _).mpr known))
  rwa [(r14w3Unknown h).1] at result

-- OO
theorem r13w1X (h : Nat) : run 2 (X ((8192+16384*h)-1))=55295+110592*h ∧ trace 2 (X ((8192+16384*h)-1))=[1,1] := by
  have h0 : run 0 (X ((8192+16384*h)-1))=24575+49152*h := by unfold run X; omega
  have p0 : run 0 (X ((8192+16384*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X ((8192+16384*h)-1))=36863+73728*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X ((8192+16384*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X ((8192+16384*h)-1))=55295+110592*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem r13w1XS (h : Nat) : run 10 (X (shift (8192+16384*h)-1))=55295+110592*h ∧ trace 10 (X (shift (8192+16384*h)-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (8192+16384*h)-1))=18874016+37748736*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (8192+16384*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (8192+16384*h)-1))=9437008+18874368*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (8192+16384*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (8192+16384*h)-1))=4718504+9437184*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (8192+16384*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (8192+16384*h)-1))=2359252+4718592*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (8192+16384*h)-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (8192+16384*h)-1))=1179626+2359296*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (8192+16384*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (8192+16384*h)-1))=589813+1179648*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (8192+16384*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (8192+16384*h)-1))=884720+1769472*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (8192+16384*h)-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (8192+16384*h)-1))=442360+884736*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (8192+16384*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (8192+16384*h)-1))=221180+442368*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (8192+16384*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (8192+16384*h)-1))=110590+221184*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (8192+16384*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (8192+16384*h)-1))=55295+110592*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOO
theorem r13w1Y (h : Nat) : run 13 (Y ((8192+16384*h)-1))=531431+1062882*h ∧ trace 13 (Y ((8192+16384*h)-1))=[1,0,1,1,0,1,1,0,1,1,0,1,1] := by
  have h0 : run 0 (Y ((8192+16384*h)-1))=221177+442368*h := by unfold run Y; omega
  have p0 : run 0 (Y ((8192+16384*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y ((8192+16384*h)-1))=331766+663552*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y ((8192+16384*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y ((8192+16384*h)-1))=165883+331776*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y ((8192+16384*h)-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y ((8192+16384*h)-1))=248825+497664*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y ((8192+16384*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y ((8192+16384*h)-1))=373238+746496*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y ((8192+16384*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y ((8192+16384*h)-1))=186619+373248*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y ((8192+16384*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y ((8192+16384*h)-1))=279929+559872*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y ((8192+16384*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y ((8192+16384*h)-1))=419894+839808*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y ((8192+16384*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y ((8192+16384*h)-1))=209947+419904*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y ((8192+16384*h)-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y ((8192+16384*h)-1))=314921+629856*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y ((8192+16384*h)-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y ((8192+16384*h)-1))=472382+944784*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y ((8192+16384*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y ((8192+16384*h)-1))=236191+472392*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y ((8192+16384*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y ((8192+16384*h)-1))=354287+708588*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y ((8192+16384*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y ((8192+16384*h)-1))=531431+1062882*h := by rw [run,h12]; unfold F; split <;> omega
  exact ⟨h13,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOO
theorem r13w1YS (h : Nat) : run 21 (Y (shift (8192+16384*h)-1))=1594295+3188646*h ∧ trace 21 (Y (shift (8192+16384*h)-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,1] := by
  have h0 : run 0 (Y (shift (8192+16384*h)-1))=169866146+339738624*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (8192+16384*h)-1))=84933073+169869312*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (8192+16384*h)-1))=127399610+254803968*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (8192+16384*h)-1))=63699805+127401984*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (8192+16384*h)-1))=95549708+191102976*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (8192+16384*h)-1))=47774854+95551488*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (8192+16384*h)-1))=23887427+47775744*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (8192+16384*h)-1))=35831141+71663616*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (8192+16384*h)-1))=53746712+107495424*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (8192+16384*h)-1))=26873356+53747712*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (8192+16384*h)-1))=13436678+26873856*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (8192+16384*h)-1))=6718339+13436928*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (8192+16384*h)-1))=10077509+20155392*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (8192+16384*h)-1))=15116264+30233088*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (8192+16384*h)-1))=7558132+15116544*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (8192+16384*h)-1))=3779066+7558272*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (8192+16384*h)-1))=1889533+3779136*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (8192+16384*h)-1))=2834300+5668704*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (8192+16384*h)-1))=1417150+2834352*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (8192+16384*h)-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (8192+16384*h)-1))=708575+1417176*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (8192+16384*h)-1))=1062863+2125764*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (8192+16384*h)-1))%2=1 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (8192+16384*h)-1))=1594295+3188646*h := by rw [run,h20]; unfold F; split <;> omega
  exact ⟨h21,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20] <;> rfl⟩

-- EEEEEOOOEOOEOEOOEEEOEEOO
theorem r13w1Known (h : Nat) : run 24 (X (50330698+100663296*h))=1594295+3188646*h ∧ trace 24 (X (50330698+100663296*h))=[0,0,0,0,0,1,1,1,0,1,1,0,1,0,1,1,0,0,0,1,0,0,1,1] := by
  have h0 : run 0 (X (50330698+100663296*h))=150992096+301989888*h := by unfold run X; omega
  have p0 : run 0 (X (50330698+100663296*h))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (50330698+100663296*h))=75496048+150994944*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (50330698+100663296*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (50330698+100663296*h))=37748024+75497472*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (50330698+100663296*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (50330698+100663296*h))=18874012+37748736*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (50330698+100663296*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (50330698+100663296*h))=9437006+18874368*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (50330698+100663296*h))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (50330698+100663296*h))=4718503+9437184*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (50330698+100663296*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (50330698+100663296*h))=7077755+14155776*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (50330698+100663296*h))%2=1 := by rw [h6]; omega
  have h7 : run 7 (X (50330698+100663296*h))=10616633+21233664*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (50330698+100663296*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (X (50330698+100663296*h))=15924950+31850496*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (50330698+100663296*h))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (50330698+100663296*h))=7962475+15925248*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (50330698+100663296*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (X (50330698+100663296*h))=11943713+23887872*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (50330698+100663296*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (X (50330698+100663296*h))=17915570+35831808*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (50330698+100663296*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (50330698+100663296*h))=8957785+17915904*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (50330698+100663296*h))%2=1 := by rw [h12]; omega
  have h13 : run 13 (X (50330698+100663296*h))=13436678+26873856*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (50330698+100663296*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (X (50330698+100663296*h))=6718339+13436928*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (50330698+100663296*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (50330698+100663296*h))=10077509+20155392*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (50330698+100663296*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (50330698+100663296*h))=15116264+30233088*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (50330698+100663296*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (X (50330698+100663296*h))=7558132+15116544*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (50330698+100663296*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (X (50330698+100663296*h))=3779066+7558272*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (50330698+100663296*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (X (50330698+100663296*h))=1889533+3779136*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (50330698+100663296*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (X (50330698+100663296*h))=2834300+5668704*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (X (50330698+100663296*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (X (50330698+100663296*h))=1417150+2834352*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (X (50330698+100663296*h))%2=0 := by rw [h21]; omega
  have h22 : run 22 (X (50330698+100663296*h))=708575+1417176*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (X (50330698+100663296*h))%2=1 := by rw [h22]; omega
  have h23 : run 23 (X (50330698+100663296*h))=1062863+2125764*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (X (50330698+100663296*h))%2=1 := by rw [h23]; omega
  have h24 : run 24 (X (50330698+100663296*h))=1594295+3188646*h := by rw [run,h23]; unfold F; split <;> omega
  exact ⟨h24,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23] <;> rfl⟩

-- EOEOEEEEOOEOOEOEEOEEEEEE
theorem r13w1Unknown (h : Nat) : run 24 (Y (50330698+100663296*h))=531431+1062882*h ∧ trace 24 (Y (50330698+100663296*h))=[0,1,0,1,0,0,0,0,1,1,0,1,1,0,1,0,0,1,0,0,0,0,0,0] := by
  have h0 : run 0 (Y (50330698+100663296*h))=1358928866+2717908992*h := by unfold run Y; omega
  have p0 : run 0 (Y (50330698+100663296*h))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (50330698+100663296*h))=679464433+1358954496*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (50330698+100663296*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (50330698+100663296*h))=1019196650+2038431744*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (50330698+100663296*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (50330698+100663296*h))=509598325+1019215872*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (50330698+100663296*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (50330698+100663296*h))=764397488+1528823808*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (50330698+100663296*h))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (50330698+100663296*h))=382198744+764411904*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (50330698+100663296*h))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (50330698+100663296*h))=191099372+382205952*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (50330698+100663296*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (Y (50330698+100663296*h))=95549686+191102976*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (50330698+100663296*h))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y (50330698+100663296*h))=47774843+95551488*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (50330698+100663296*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y (50330698+100663296*h))=71662265+143327232*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (50330698+100663296*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y (50330698+100663296*h))=107493398+214990848*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (50330698+100663296*h))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (50330698+100663296*h))=53746699+107495424*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (50330698+100663296*h))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (50330698+100663296*h))=80620049+161243136*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (50330698+100663296*h))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (50330698+100663296*h))=120930074+241864704*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (50330698+100663296*h))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (50330698+100663296*h))=60465037+120932352*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (50330698+100663296*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (Y (50330698+100663296*h))=90697556+181398528*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (50330698+100663296*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (50330698+100663296*h))=45348778+90699264*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (50330698+100663296*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (50330698+100663296*h))=22674389+45349632*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (50330698+100663296*h))%2=1 := by rw [h17]; omega
  have h18 : run 18 (Y (50330698+100663296*h))=34011584+68024448*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (50330698+100663296*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (50330698+100663296*h))=17005792+34012224*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (50330698+100663296*h))%2=0 := by rw [h19]; omega
  have h20 : run 20 (Y (50330698+100663296*h))=8502896+17006112*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (50330698+100663296*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (Y (50330698+100663296*h))=4251448+8503056*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (50330698+100663296*h))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (50330698+100663296*h))=2125724+4251528*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (50330698+100663296*h))%2=0 := by rw [h22]; omega
  have h23 : run 23 (Y (50330698+100663296*h))=1062862+2125764*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (Y (50330698+100663296*h))%2=0 := by rw [h23]; omega
  have h24 : run 24 (Y (50330698+100663296*h))=531431+1062882*h := by rw [run,h23]; unfold F; split <;> omega
  exact ⟨h24,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23] <;> rfl⟩

theorem r13w1Source (h : Nat) : X (50330698+100663296*h)=150992096+301989888*h ∧ X (50330698+100663296*h)%9=5 ∧ ¬3 ∣ ((50330698+100663296*h)+1) ∧ ((50330698+100663296*h)+1)%2=1 := by unfold X; omega

theorem r13w1 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (h : Nat) (ps : P C (shift (8192+16384*h)-1)) : P C ((8192+16384*h)-1) := by
  intro hx
  have c := (along stable 2 _).mp hx
  rw [(r13w1X h).1, ← (r13w1XS h).1] at c
  have known := (along stable 21 _).mp (ps ((along stable 10 _).mpr c))
  rw [(r13w1YS h).1] at known
  apply (along stable 13 _).mpr
  rw [(r13w1Y h).1]
  rw [← (r13w1Known h).1] at known
  have pv := base (50330698+100663296*h) (by omega) (by omega)
  have result := (along stable 24 _).mp (pv ((along stable 24 _).mpr known))
  rwa [(r13w1Unknown h).1] at result

-- OO
theorem r12w93X (h : Nat) : run 2 (X ((380928+1327104*h)-1))=2571263+8957952*h ∧ trace 2 (X ((380928+1327104*h)-1))=[1,1] := by
  have h0 : run 0 (X ((380928+1327104*h)-1))=1142783+3981312*h := by unfold run X; omega
  have p0 : run 0 (X ((380928+1327104*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X ((380928+1327104*h)-1))=1714175+5971968*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X ((380928+1327104*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X ((380928+1327104*h)-1))=2571263+8957952*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem r12w93XS (h : Nat) : run 10 (X (shift (380928+1327104*h)-1))=2571263+8957952*h ∧ trace 10 (X (shift (380928+1327104*h)-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (380928+1327104*h)-1))=877657760+3057647616*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (380928+1327104*h)-1))=438828880+1528823808*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (380928+1327104*h)-1))=219414440+764411904*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (380928+1327104*h)-1))=109707220+382205952*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (380928+1327104*h)-1))=54853610+191102976*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (380928+1327104*h)-1))=27426805+95551488*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (380928+1327104*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (380928+1327104*h)-1))=41140208+143327232*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (380928+1327104*h)-1))=20570104+71663616*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (380928+1327104*h)-1))=10285052+35831808*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (380928+1327104*h)-1))=5142526+17915904*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (380928+1327104*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (380928+1327104*h)-1))=2571263+8957952*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOEE
theorem r12w93Y (h : Nat) : run 14 (Y ((380928+1327104*h)-1))=4118666+14348907*h ∧ trace 14 (Y ((380928+1327104*h)-1))=[1,0,1,1,0,1,1,0,1,1,0,1,0,0] := by
  have h0 : run 0 (Y ((380928+1327104*h)-1))=10285049+35831808*h := by unfold run Y; omega
  have p0 : run 0 (Y ((380928+1327104*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y ((380928+1327104*h)-1))=15427574+53747712*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y ((380928+1327104*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y ((380928+1327104*h)-1))=7713787+26873856*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y ((380928+1327104*h)-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y ((380928+1327104*h)-1))=11570681+40310784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y ((380928+1327104*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y ((380928+1327104*h)-1))=17356022+60466176*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y ((380928+1327104*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y ((380928+1327104*h)-1))=8678011+30233088*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y ((380928+1327104*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y ((380928+1327104*h)-1))=13017017+45349632*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y ((380928+1327104*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y ((380928+1327104*h)-1))=19525526+68024448*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y ((380928+1327104*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y ((380928+1327104*h)-1))=9762763+34012224*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y ((380928+1327104*h)-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y ((380928+1327104*h)-1))=14644145+51018336*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y ((380928+1327104*h)-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y ((380928+1327104*h)-1))=21966218+76527504*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y ((380928+1327104*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y ((380928+1327104*h)-1))=10983109+38263752*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y ((380928+1327104*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y ((380928+1327104*h)-1))=16474664+57395628*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y ((380928+1327104*h)-1))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y ((380928+1327104*h)-1))=8237332+28697814*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y ((380928+1327104*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y ((380928+1327104*h)-1))=4118666+14348907*h := by rw [run,h13]; unfold F; split <;> omega
  exact ⟨h14,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOEO
theorem r12w93YS (h : Nat) : run 22 (Y (shift (380928+1327104*h)-1))=37067996+129140163*h ∧ trace 22 (Y (shift (380928+1327104*h)-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,0,1] := by
  have h0 : run 0 (Y (shift (380928+1327104*h)-1))=7898919842+27518828544*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (380928+1327104*h)-1))=3949459921+13759414272*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (380928+1327104*h)-1))=5924189882+20639121408*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (380928+1327104*h)-1))=2962094941+10319560704*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (380928+1327104*h)-1))=4443142412+15479341056*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (380928+1327104*h)-1))=2221571206+7739670528*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (380928+1327104*h)-1))=1110785603+3869835264*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (380928+1327104*h)-1))=1666178405+5804752896*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (380928+1327104*h)-1))=2499267608+8707129344*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (380928+1327104*h)-1))=1249633804+4353564672*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (380928+1327104*h)-1))=624816902+2176782336*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (380928+1327104*h)-1))=312408451+1088391168*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (380928+1327104*h)-1))=468612677+1632586752*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (380928+1327104*h)-1))=702919016+2448880128*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (380928+1327104*h)-1))=351459508+1224440064*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (380928+1327104*h)-1))=175729754+612220032*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (380928+1327104*h)-1))=87864877+306110016*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (380928+1327104*h)-1))=131797316+459165024*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (380928+1327104*h)-1))=65898658+229582512*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (380928+1327104*h)-1))=32949329+114791256*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (380928+1327104*h)-1))=49423994+172186884*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (380928+1327104*h)-1))%2=0 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (380928+1327104*h)-1))=24711997+86093442*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (shift (380928+1327104*h)-1))%2=1 := by rw [h21]; omega
  have h22 : run 22 (Y (shift (380928+1327104*h)-1))=37067996+129140163*h := by rw [run,h21]; unfold F; split <;> omega
  exact ⟨h22,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21] <;> rfl⟩

-- EEEEEOEEOEOEOOOOEOOOEEEOOOEE
theorem r12w93Known (h : Nat) : run 28 (X (2080373898+7247757312*h))=37067996+129140163*h ∧ trace 28 (X (2080373898+7247757312*h))=[0,0,0,0,0,1,0,0,1,0,1,0,1,1,1,1,0,1,1,1,0,0,0,1,1,1,0,0] := by
  have h0 : run 0 (X (2080373898+7247757312*h))=6241121696+21743271936*h := by unfold run X; omega
  have p0 : run 0 (X (2080373898+7247757312*h))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (2080373898+7247757312*h))=3120560848+10871635968*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (2080373898+7247757312*h))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (2080373898+7247757312*h))=1560280424+5435817984*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (2080373898+7247757312*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (2080373898+7247757312*h))=780140212+2717908992*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (2080373898+7247757312*h))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (2080373898+7247757312*h))=390070106+1358954496*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (2080373898+7247757312*h))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (2080373898+7247757312*h))=195035053+679477248*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (2080373898+7247757312*h))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (2080373898+7247757312*h))=292552580+1019215872*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (2080373898+7247757312*h))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (2080373898+7247757312*h))=146276290+509607936*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (2080373898+7247757312*h))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (2080373898+7247757312*h))=73138145+254803968*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (2080373898+7247757312*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (X (2080373898+7247757312*h))=109707218+382205952*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (2080373898+7247757312*h))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (2080373898+7247757312*h))=54853609+191102976*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (X (2080373898+7247757312*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (X (2080373898+7247757312*h))=82280414+286654464*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (X (2080373898+7247757312*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (X (2080373898+7247757312*h))=41140207+143327232*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (X (2080373898+7247757312*h))%2=1 := by rw [h12]; omega
  have h13 : run 13 (X (2080373898+7247757312*h))=61710311+214990848*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (X (2080373898+7247757312*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (X (2080373898+7247757312*h))=92565467+322486272*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (X (2080373898+7247757312*h))%2=1 := by rw [h14]; omega
  have h15 : run 15 (X (2080373898+7247757312*h))=138848201+483729408*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (X (2080373898+7247757312*h))%2=1 := by rw [h15]; omega
  have h16 : run 16 (X (2080373898+7247757312*h))=208272302+725594112*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (X (2080373898+7247757312*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (X (2080373898+7247757312*h))=104136151+362797056*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (X (2080373898+7247757312*h))%2=1 := by rw [h17]; omega
  have h18 : run 18 (X (2080373898+7247757312*h))=156204227+544195584*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (X (2080373898+7247757312*h))%2=1 := by rw [h18]; omega
  have h19 : run 19 (X (2080373898+7247757312*h))=234306341+816293376*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (X (2080373898+7247757312*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (X (2080373898+7247757312*h))=351459512+1224440064*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (X (2080373898+7247757312*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (X (2080373898+7247757312*h))=175729756+612220032*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (X (2080373898+7247757312*h))%2=0 := by rw [h21]; omega
  have h22 : run 22 (X (2080373898+7247757312*h))=87864878+306110016*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (X (2080373898+7247757312*h))%2=0 := by rw [h22]; omega
  have h23 : run 23 (X (2080373898+7247757312*h))=43932439+153055008*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (X (2080373898+7247757312*h))%2=1 := by rw [h23]; omega
  have h24 : run 24 (X (2080373898+7247757312*h))=65898659+229582512*h := by rw [run,h23]; unfold F; split <;> omega
  have p24 : run 24 (X (2080373898+7247757312*h))%2=1 := by rw [h24]; omega
  have h25 : run 25 (X (2080373898+7247757312*h))=98847989+344373768*h := by rw [run,h24]; unfold F; split <;> omega
  have p25 : run 25 (X (2080373898+7247757312*h))%2=1 := by rw [h25]; omega
  have h26 : run 26 (X (2080373898+7247757312*h))=148271984+516560652*h := by rw [run,h25]; unfold F; split <;> omega
  have p26 : run 26 (X (2080373898+7247757312*h))%2=0 := by rw [h26]; omega
  have h27 : run 27 (X (2080373898+7247757312*h))=74135992+258280326*h := by rw [run,h26]; unfold F; split <;> omega
  have p27 : run 27 (X (2080373898+7247757312*h))%2=0 := by rw [h27]; omega
  have h28 : run 28 (X (2080373898+7247757312*h))=37067996+129140163*h := by rw [run,h27]; unfold F; split <;> omega
  exact ⟨h28,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27] <;> rfl⟩

-- EOEOEEOOOOOEEOEEEEEOEEEEEEEE
theorem r12w93Unknown (h : Nat) : run 28 (Y (2080373898+7247757312*h))=4118666+14348907*h ∧ trace 28 (Y (2080373898+7247757312*h))=[0,1,0,1,0,0,1,1,1,1,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0] := by
  have h0 : run 0 (Y (2080373898+7247757312*h))=56170095266+195689447424*h := by unfold run Y; omega
  have p0 : run 0 (Y (2080373898+7247757312*h))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (2080373898+7247757312*h))=28085047633+97844723712*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (2080373898+7247757312*h))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (2080373898+7247757312*h))=42127571450+146767085568*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (2080373898+7247757312*h))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (2080373898+7247757312*h))=21063785725+73383542784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (2080373898+7247757312*h))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (2080373898+7247757312*h))=31595678588+110075314176*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (2080373898+7247757312*h))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (2080373898+7247757312*h))=15797839294+55037657088*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (2080373898+7247757312*h))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (2080373898+7247757312*h))=7898919647+27518828544*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (2080373898+7247757312*h))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (2080373898+7247757312*h))=11848379471+41278242816*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (2080373898+7247757312*h))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (2080373898+7247757312*h))=17772569207+61917364224*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (2080373898+7247757312*h))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y (2080373898+7247757312*h))=26658853811+92876046336*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (2080373898+7247757312*h))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y (2080373898+7247757312*h))=39988280717+139314069504*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (2080373898+7247757312*h))%2=1 := by rw [h10]; omega
  have h11 : run 11 (Y (2080373898+7247757312*h))=59982421076+208971104256*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (2080373898+7247757312*h))%2=0 := by rw [h11]; omega
  have h12 : run 12 (Y (2080373898+7247757312*h))=29991210538+104485552128*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (2080373898+7247757312*h))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y (2080373898+7247757312*h))=14995605269+52242776064*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (2080373898+7247757312*h))%2=1 := by rw [h13]; omega
  have h14 : run 14 (Y (2080373898+7247757312*h))=22493407904+78364164096*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (2080373898+7247757312*h))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (2080373898+7247757312*h))=11246703952+39182082048*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (2080373898+7247757312*h))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (2080373898+7247757312*h))=5623351976+19591041024*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (2080373898+7247757312*h))%2=0 := by rw [h16]; omega
  have h17 : run 17 (Y (2080373898+7247757312*h))=2811675988+9795520512*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (2080373898+7247757312*h))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (2080373898+7247757312*h))=1405837994+4897760256*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (2080373898+7247757312*h))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (2080373898+7247757312*h))=702918997+2448880128*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (2080373898+7247757312*h))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (2080373898+7247757312*h))=1054378496+3673320192*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (2080373898+7247757312*h))%2=0 := by rw [h20]; omega
  have h21 : run 21 (Y (2080373898+7247757312*h))=527189248+1836660096*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (2080373898+7247757312*h))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (2080373898+7247757312*h))=263594624+918330048*h := by rw [run,h21]; unfold F; split <;> omega
  have p22 : run 22 (Y (2080373898+7247757312*h))%2=0 := by rw [h22]; omega
  have h23 : run 23 (Y (2080373898+7247757312*h))=131797312+459165024*h := by rw [run,h22]; unfold F; split <;> omega
  have p23 : run 23 (Y (2080373898+7247757312*h))%2=0 := by rw [h23]; omega
  have h24 : run 24 (Y (2080373898+7247757312*h))=65898656+229582512*h := by rw [run,h23]; unfold F; split <;> omega
  have p24 : run 24 (Y (2080373898+7247757312*h))%2=0 := by rw [h24]; omega
  have h25 : run 25 (Y (2080373898+7247757312*h))=32949328+114791256*h := by rw [run,h24]; unfold F; split <;> omega
  have p25 : run 25 (Y (2080373898+7247757312*h))%2=0 := by rw [h25]; omega
  have h26 : run 26 (Y (2080373898+7247757312*h))=16474664+57395628*h := by rw [run,h25]; unfold F; split <;> omega
  have p26 : run 26 (Y (2080373898+7247757312*h))%2=0 := by rw [h26]; omega
  have h27 : run 27 (Y (2080373898+7247757312*h))=8237332+28697814*h := by rw [run,h26]; unfold F; split <;> omega
  have p27 : run 27 (Y (2080373898+7247757312*h))%2=0 := by rw [h27]; omega
  have h28 : run 28 (Y (2080373898+7247757312*h))=4118666+14348907*h := by rw [run,h27]; unfold F; split <;> omega
  exact ⟨h28,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27] <;> rfl⟩

theorem r12w93Source (h : Nat) : X (2080373898+7247757312*h)=6241121696+21743271936*h ∧ X (2080373898+7247757312*h)%9=2 ∧ ¬3 ∣ ((2080373898+7247757312*h)+1) ∧ ((2080373898+7247757312*h)+1)%2=1 := by unfold X; omega

theorem r12w93 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (h : Nat) (ps : P C (shift (380928+1327104*h)-1)) : P C ((380928+1327104*h)-1) := by
  intro hx
  have c := (along stable 2 _).mp hx
  rw [(r12w93X h).1, ← (r12w93XS h).1] at c
  have known := (along stable 22 _).mp (ps ((along stable 10 _).mpr c))
  rw [(r12w93YS h).1] at known
  apply (along stable 14 _).mpr
  rw [(r12w93Y h).1]
  rw [← (r12w93Known h).1] at known
  have pv := base (2080373898+7247757312*h) (by omega) (by omega)
  have result := (along stable 28 _).mp (pv ((along stable 28 _).mpr known))
  rwa [(r12w93Unknown h).1] at result

-- OO
theorem r12w255X (h : Nat) : run 2 (X ((1044480+1327104*h)-1))=7050239+8957952*h ∧ trace 2 (X ((1044480+1327104*h)-1))=[1,1] := by
  have h0 : run 0 (X ((1044480+1327104*h)-1))=3133439+3981312*h := by unfold run X; omega
  have p0 : run 0 (X ((1044480+1327104*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (X ((1044480+1327104*h)-1))=4700159+5971968*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X ((1044480+1327104*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (X ((1044480+1327104*h)-1))=7050239+8957952*h := by rw [run,h1]; unfold F; split <;> omega
  exact ⟨h2,by simp only [trace,p0,p1] <;> rfl⟩

-- EEEEEOEEEE
theorem r12w255XS (h : Nat) : run 10 (X (shift (1044480+1327104*h)-1))=7050239+8957952*h ∧ trace 10 (X (shift (1044480+1327104*h)-1))=[0,0,0,0,0,1,0,0,0,0] := by
  have h0 : run 0 (X (shift (1044480+1327104*h)-1))=2406481568+3057647616*h := by unfold run X shift; omega
  have p0 : run 0 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (X (shift (1044480+1327104*h)-1))=1203240784+1528823808*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (X (shift (1044480+1327104*h)-1))=601620392+764411904*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (X (shift (1044480+1327104*h)-1))=300810196+382205952*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h3]; omega
  have h4 : run 4 (X (shift (1044480+1327104*h)-1))=150405098+191102976*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (X (shift (1044480+1327104*h)-1))=75202549+95551488*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (X (shift (1044480+1327104*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (X (shift (1044480+1327104*h)-1))=112803824+143327232*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h6]; omega
  have h7 : run 7 (X (shift (1044480+1327104*h)-1))=56401912+71663616*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (X (shift (1044480+1327104*h)-1))=28200956+35831808*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (X (shift (1044480+1327104*h)-1))=14100478+17915904*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (X (shift (1044480+1327104*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (X (shift (1044480+1327104*h)-1))=7050239+8957952*h := by rw [run,h9]; unfold F; split <;> omega
  exact ⟨h10,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> rfl⟩

-- OEOOEOOEOOEOEO
theorem r12w255Y (h : Nat) : run 14 (Y ((1044480+1327104*h)-1))=33879359+43046721*h ∧ trace 14 (Y ((1044480+1327104*h)-1))=[1,0,1,1,0,1,1,0,1,1,0,1,0,1] := by
  have h0 : run 0 (Y ((1044480+1327104*h)-1))=28200953+35831808*h := by unfold run Y; omega
  have p0 : run 0 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h0]; omega
  have h1 : run 1 (Y ((1044480+1327104*h)-1))=42301430+53747712*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y ((1044480+1327104*h)-1))%2=0 := by rw [h1]; omega
  have h2 : run 2 (Y ((1044480+1327104*h)-1))=21150715+26873856*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h2]; omega
  have h3 : run 3 (Y ((1044480+1327104*h)-1))=31726073+40310784*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y ((1044480+1327104*h)-1))=47589110+60466176*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y ((1044480+1327104*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y ((1044480+1327104*h)-1))=23794555+30233088*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h5]; omega
  have h6 : run 6 (Y ((1044480+1327104*h)-1))=35691833+45349632*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y ((1044480+1327104*h)-1))=53537750+68024448*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y ((1044480+1327104*h)-1))%2=0 := by rw [h7]; omega
  have h8 : run 8 (Y ((1044480+1327104*h)-1))=26768875+34012224*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h8]; omega
  have h9 : run 9 (Y ((1044480+1327104*h)-1))=40153313+51018336*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h9]; omega
  have h10 : run 10 (Y ((1044480+1327104*h)-1))=60229970+76527504*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y ((1044480+1327104*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y ((1044480+1327104*h)-1))=30114985+38263752*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y ((1044480+1327104*h)-1))=45172478+57395628*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y ((1044480+1327104*h)-1))%2=0 := by rw [h12]; omega
  have h13 : run 13 (Y ((1044480+1327104*h)-1))=22586239+28697814*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y ((1044480+1327104*h)-1))%2=1 := by rw [h13]; omega
  have h14 : run 14 (Y ((1044480+1327104*h)-1))=33879359+43046721*h := by rw [run,h13]; unfold F; split <;> omega
  exact ⟨h14,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13] <;> rfl⟩

-- EOEOEEOOEEEOOEEEOEEOEE
theorem r12w255YS (h : Nat) : run 22 (Y (shift (1044480+1327104*h)-1))=33879359+43046721*h ∧ trace 22 (Y (shift (1044480+1327104*h)-1))=[0,1,0,1,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,0,0] := by
  have h0 : run 0 (Y (shift (1044480+1327104*h)-1))=21658334114+27518828544*h := by unfold run Y shift; omega
  have p0 : run 0 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h0]; omega
  have h1 : run 1 (Y (shift (1044480+1327104*h)-1))=10829167057+13759414272*h := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h1]; omega
  have h2 : run 2 (Y (shift (1044480+1327104*h)-1))=16243750586+20639121408*h := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h2]; omega
  have h3 : run 3 (Y (shift (1044480+1327104*h)-1))=8121875293+10319560704*h := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h3]; omega
  have h4 : run 4 (Y (shift (1044480+1327104*h)-1))=12182812940+15479341056*h := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h4]; omega
  have h5 : run 5 (Y (shift (1044480+1327104*h)-1))=6091406470+7739670528*h := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h5]; omega
  have h6 : run 6 (Y (shift (1044480+1327104*h)-1))=3045703235+3869835264*h := by rw [run,h5]; unfold F; split <;> omega
  have p6 : run 6 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h6]; omega
  have h7 : run 7 (Y (shift (1044480+1327104*h)-1))=4568554853+5804752896*h := by rw [run,h6]; unfold F; split <;> omega
  have p7 : run 7 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h7]; omega
  have h8 : run 8 (Y (shift (1044480+1327104*h)-1))=6852832280+8707129344*h := by rw [run,h7]; unfold F; split <;> omega
  have p8 : run 8 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h8]; omega
  have h9 : run 9 (Y (shift (1044480+1327104*h)-1))=3426416140+4353564672*h := by rw [run,h8]; unfold F; split <;> omega
  have p9 : run 9 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h9]; omega
  have h10 : run 10 (Y (shift (1044480+1327104*h)-1))=1713208070+2176782336*h := by rw [run,h9]; unfold F; split <;> omega
  have p10 : run 10 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h10]; omega
  have h11 : run 11 (Y (shift (1044480+1327104*h)-1))=856604035+1088391168*h := by rw [run,h10]; unfold F; split <;> omega
  have p11 : run 11 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h11]; omega
  have h12 : run 12 (Y (shift (1044480+1327104*h)-1))=1284906053+1632586752*h := by rw [run,h11]; unfold F; split <;> omega
  have p12 : run 12 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h12]; omega
  have h13 : run 13 (Y (shift (1044480+1327104*h)-1))=1927359080+2448880128*h := by rw [run,h12]; unfold F; split <;> omega
  have p13 : run 13 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h13]; omega
  have h14 : run 14 (Y (shift (1044480+1327104*h)-1))=963679540+1224440064*h := by rw [run,h13]; unfold F; split <;> omega
  have p14 : run 14 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h14]; omega
  have h15 : run 15 (Y (shift (1044480+1327104*h)-1))=481839770+612220032*h := by rw [run,h14]; unfold F; split <;> omega
  have p15 : run 15 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h15]; omega
  have h16 : run 16 (Y (shift (1044480+1327104*h)-1))=240919885+306110016*h := by rw [run,h15]; unfold F; split <;> omega
  have p16 : run 16 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h16]; omega
  have h17 : run 17 (Y (shift (1044480+1327104*h)-1))=361379828+459165024*h := by rw [run,h16]; unfold F; split <;> omega
  have p17 : run 17 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h17]; omega
  have h18 : run 18 (Y (shift (1044480+1327104*h)-1))=180689914+229582512*h := by rw [run,h17]; unfold F; split <;> omega
  have p18 : run 18 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h18]; omega
  have h19 : run 19 (Y (shift (1044480+1327104*h)-1))=90344957+114791256*h := by rw [run,h18]; unfold F; split <;> omega
  have p19 : run 19 (Y (shift (1044480+1327104*h)-1))%2=1 := by rw [h19]; omega
  have h20 : run 20 (Y (shift (1044480+1327104*h)-1))=135517436+172186884*h := by rw [run,h19]; unfold F; split <;> omega
  have p20 : run 20 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h20]; omega
  have h21 : run 21 (Y (shift (1044480+1327104*h)-1))=67758718+86093442*h := by rw [run,h20]; unfold F; split <;> omega
  have p21 : run 21 (Y (shift (1044480+1327104*h)-1))%2=0 := by rw [h21]; omega
  have h22 : run 22 (Y (shift (1044480+1327104*h)-1))=33879359+43046721*h := by rw [run,h21]; unfold F; split <;> omega
  exact ⟨h22,by simp only [trace,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21] <;> rfl⟩

theorem r12w255 (stable : ∀ n, C n ↔ C (F n)) (h : Nat) (ps : P C (shift (1044480+1327104*h)-1)) : P C ((1044480+1327104*h)-1) := by
  intro hx
  have c := (along stable 2 _).mp hx
  rw [(r12w255X h).1, ← (r12w255XS h).1] at c
  have known := (along stable 22 _).mp (ps ((along stable 10 _).mpr c))
  rw [(r12w255YS h).1] at known
  apply (along stable 14 _).mpr
  rw [(r12w255Y h).1]
  exact known

private theorem fromShift (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C)
    (s : Nat) (hs : 0<s) (hd : 8192 ∣ s) (ps : P C (shift s-1)) : P C (s-1) := by
  by_cases lg : 32768 ∣ s
  · exact (ShortBase701.bridge stable s hs lg).mpr ps
  obtain ⟨k,hk⟩ := hd
  have casesK : k%2=1 ∨ k%16=10 ∨ k%16=2 ∨ k%8=6 := by omega
  rcases casesK with g|g|g|g
  · have e : s=8192+16384*(k/2) := by omega
    rw [e] at ps ⊢
    exact r13w1 stable base _ ps
  · have e : s=81920+131072*(k/16) := by omega
    rw [e] at ps ⊢
    exact r14w5 stable base _ ps
  · have e : s=16384+131072*(k/16) := by omega
    rw [e] at ps ⊢
    exact r14w1 stable base _ ps
  · have e : s=49152+65536*(k/8) := by omega
    rw [e] at ps ⊢
    exact r14w3 stable base _ ps

theorem zero (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (b65 : Base65 C) (u : Nat) (nz : ¬3 ∣ (u+1)) : P C u := by
  by_cases lg : 8192 ∣ (u+1)
  · apply fromShift stable base (u+1) (by omega) lg
    apply shortOne stable base b65 _ (256*(u+1)-39) <;> first
      | exact shiftedCut stable base _ (by omega)
      | omega
      | unfold shift; omega
  · exact base u nz lg

theorem shifted65 (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (b65 : Base65 C)
    (u : Nat) (gu : u%81=65) : P C (shift (u+1)-1) := by
  let k := u/81
  let K := 5619+6912*k
  have eq : shift (u+1)-1=8+9*(K-1) := by unfold shift K k; omega
  have rv : 7+8*(K-1)=23+27*(1664+2048*k) := by dsimp [K]; omega
  obtain ⟨hx,hy,_,_⟩ := TernaryReduction.row3_3 (K-1)
  rw [← eq,rv] at hx hy
  apply TernaryFamilies.transfer stable hx hy _ (shiftedCut stable base _ (by omega))
  obtain ⟨ax,ay,_,_⟩ := TernaryReduction.row9_8 (1664+2048*k)
  apply TernaryFamilies.transfer stable ax ay (base _ (by omega) (by omega))
  exact TernaryReduction.cut stable (zero stable base b65) _ (by omega)

set_option maxHeartbeats 2000000 in
theorem structural (stable : ∀ n, C n ↔ C (F n)) (base : Base0 C) (b65 : Base65 C) : ∀ u, P C u := by
  apply TernaryReduction.structural stable (zero stable base b65)
  intro u gu
  by_cases lg : 4096 ∣ (u+1)
  · have ps := shifted65 stable base b65 u gu
    by_cases high : 8192 ∣ (u+1)
    · exact fromShift stable base (u+1) (by omega) high ps
    obtain ⟨w,hw⟩ := lg
    have odd : w%2=1 := by omega
    have mod81 : (4096*w)%81=66 := by rw [← hw]; omega
    have splitW : w%324=93 ∨ w%324=255 := by
      clear ps high hw gu u
      have reduced : w%81=12 := by
        calc
          w%81 = ((81*1871+1)*w)%81 := by rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul, Nat.add_mod]; simp
          _ = (37*(4096*w))%81 := by rw [← Nat.mul_assoc]
          _ = 12 := by rw [Nat.mul_mod, mod81]
      have residue : w%162=93 := by omega
      let h := w/162
      have form : w=93+162*h := by dsimp [h]; omega
      by_cases even : h%2=0
      · have : w=93+324*(h/2) := by omega
        omega
      · have : w=255+324*(h/2) := by omega
        omega
    rcases splitW with hg|hg
    · have e : u+1=380928+1327104*(w/324) := by omega
      rw [e] at ps
      simpa only [← e,Nat.add_sub_cancel] using r12w93 stable base (w/324) ps
    · have e : u+1=1044480+1327104*(w/324) := by omega
      rw [e] at ps
      simpa only [← e,Nat.add_sub_cancel] using r12w255 stable (w/324) ps
  · exact b65 u gu lg
end Fusion701
