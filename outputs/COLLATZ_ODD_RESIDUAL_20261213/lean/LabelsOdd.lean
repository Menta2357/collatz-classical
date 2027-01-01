import Base0Anchor45

namespace LabelsOdd

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (shortcut orbit orbit_add shortcut_even shortcut_odd)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def Collatz : Prop := ∀ n : Nat, 0<n → Converges n
def ExteriorOddY : Prop :=
  ∀ a : Nat, a%2=1 → a%32≠13 → Converges (Y a)

def HybridOdd : Prop :=
  ∀ a : Nat, a%2=1 → a%32≠13 →
    (a%27=23 → ¬Base0Direct27.Direct a → Transfer a) ∧
    (a%27=12 → ¬Base0Direct27.Direct a → Transfer a) ∧
    (a%27≠23 → a%27≠12 → Converges (Y a))

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem phase13_book (q : Nat) :
    Path (Y (13+32*q)) 4 (Y (7+18*q)) 2 5 "OOEE" := by
  have book : Path 371 4 209 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13+32*q)=371+864*q by unfold Y; omega,
      show Y (7+18*q)=209+486*q by unfold Y; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) q

theorem phase23_book (q : Nat) :
    Path (Y (1+2*q)) 1 (X (23+27*q)) 1 1 "O" := by
  have book : Path 47 1 71 1 1 "O" := by
    unfold Path
    decide +kernel
  rw [show Y (1+2*q)=47+54*q by unfold Y; omega,
      show X (23+27*q)=71+81*q by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

theorem phase12_book (q : Nat) :
    Path (Y (3+8*q)) 3 (X (12+27*q)) 1 1 "OEE" := by
  have book : Path 101 3 38 1 1 "OEE" := by
    unfold Path
    decide +kernel
  rw [show Y (3+8*q)=101+216*q by unfold Y; omega,
      show X (12+27*q)=38+81*q by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) q

theorem phase23_source (q : Nat) :
    Y (1+2*q)=2*(23+27*q)+1 := by unfold Y; omega

theorem phase12_source (q : Nat) :
    Y (3+8*q)=8*(12+27*q)+5 := by unfold Y; omega

theorem allOddY_of_hybrid (hyb : HybridOdd) :
    ∀ a : Nat, a%2=1 → Converges (Y a) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro odd
    by_cases thirteen : a%32=13
    · let q := a/32
      have form : a=13+32*q := by dsimp [q]; omega
      have lower : 7+18*q<a := by omega
      have targetOdd : (7+18*q)%2=1 := by omega
      have hc := ih (7+18*q) lower targetOdd
      rw [form]
      exact (pathConv (phase13_book q)).mpr hc
    by_cases twentyThree : a%27=23
    · let q := a/27
      have form : a=23+27*q := by dsimp [q]; omega
      have lower : 1+2*q<a := by omega
      have hc := ih (1+2*q) lower (by omega)
      have hx : Converges (X a) := by
        rw [form]
        exact (pathConv (phase23_book q)).mp hc
      by_cases direct : Base0Direct27.Direct a
      · exact (Base0Direct27.transfer a direct) hx
      · exact ((hyb a odd thirteen).1 twentyThree direct) hx
    by_cases twelve : a%27=12
    · let q := a/27
      have form : a=12+27*q := by dsimp [q]; omega
      have lower : 3+8*q<a := by omega
      have hc := ih (3+8*q) lower (by omega)
      have hx : Converges (X a) := by
        rw [form]
        exact (pathConv (phase12_book q)).mp hc
      by_cases direct : Base0Direct27.Direct a
      · exact (Base0Direct27.transfer a direct) hx
      · exact ((hyb a odd thirteen).2.1 twelve direct) hx
    exact (hyb a odd thirteen).2.2 twentyThree twelve

-- BEGIN GENERATED RESIDUE
private theorem residueWitness :
    ∀ r : Fin 81, r.val%3≠0 →
      ∃ e : Fin 55, 1≤e.val ∧ (2^e.val*r.val)%81=61 := by
  intro r unit
  have bound := r.isLt
  have cases : r.val=1 ∨ r.val=2 ∨ r.val=4 ∨ r.val=5 ∨ r.val=7 ∨ r.val=8 ∨ r.val=10 ∨ r.val=11 ∨ r.val=13 ∨ r.val=14 ∨ r.val=16 ∨ r.val=17 ∨ r.val=19 ∨ r.val=20 ∨ r.val=22 ∨ r.val=23 ∨ r.val=25 ∨ r.val=26 ∨ r.val=28 ∨ r.val=29 ∨ r.val=31 ∨ r.val=32 ∨ r.val=34 ∨ r.val=35 ∨ r.val=37 ∨ r.val=38 ∨ r.val=40 ∨ r.val=41 ∨ r.val=43 ∨ r.val=44 ∨ r.val=46 ∨ r.val=47 ∨ r.val=49 ∨ r.val=50 ∨ r.val=52 ∨ r.val=53 ∨ r.val=55 ∨ r.val=56 ∨ r.val=58 ∨ r.val=59 ∨ r.val=61 ∨ r.val=62 ∨ r.val=64 ∨ r.val=65 ∨ r.val=67 ∨ r.val=68 ∨ r.val=70 ∨ r.val=71 ∨ r.val=73 ∨ r.val=74 ∨ r.val=76 ∨ r.val=77 ∨ r.val=79 ∨ r.val=80 := by omega
  rcases cases with h1 | h2 | h4 | h5 | h7 | h8 | h10 | h11 | h13 | h14 | h16 | h17 | h19 | h20 | h22 | h23 | h25 | h26 | h28 | h29 | h31 | h32 | h34 | h35 | h37 | h38 | h40 | h41 | h43 | h44 | h46 | h47 | h49 | h50 | h52 | h53 | h55 | h56 | h58 | h59 | h61 | h62 | h64 | h65 | h67 | h68 | h70 | h71 | h73 | h74 | h76 | h77 | h79 | h80
  · refine ⟨⟨52, by decide⟩, by decide, ?_⟩
    rw [h1]
    decide +kernel
  · refine ⟨⟨51, by decide⟩, by decide, ?_⟩
    rw [h2]
    decide +kernel
  · refine ⟨⟨50, by decide⟩, by decide, ?_⟩
    rw [h4]
    decide +kernel
  · refine ⟨⟨29, by decide⟩, by decide, ?_⟩
    rw [h5]
    decide +kernel
  · refine ⟨⟨36, by decide⟩, by decide, ?_⟩
    rw [h7]
    decide +kernel
  · refine ⟨⟨49, by decide⟩, by decide, ?_⟩
    rw [h8]
    decide +kernel
  · refine ⟨⟨28, by decide⟩, by decide, ?_⟩
    rw [h10]
    decide +kernel
  · refine ⟨⟨39, by decide⟩, by decide, ?_⟩
    rw [h11]
    decide +kernel
  · refine ⟨⟨44, by decide⟩, by decide, ?_⟩
    rw [h13]
    decide +kernel
  · refine ⟨⟨35, by decide⟩, by decide, ?_⟩
    rw [h14]
    decide +kernel
  · refine ⟨⟨48, by decide⟩, by decide, ?_⟩
    rw [h16]
    decide +kernel
  · refine ⟨⟨19, by decide⟩, by decide, ?_⟩
    rw [h17]
    decide +kernel
  · refine ⟨⟨4, by decide⟩, by decide, ?_⟩
    rw [h19]
    decide +kernel
  · refine ⟨⟨27, by decide⟩, by decide, ?_⟩
    rw [h20]
    decide +kernel
  · refine ⟨⟨38, by decide⟩, by decide, ?_⟩
    rw [h22]
    decide +kernel
  · refine ⟨⟨41, by decide⟩, by decide, ?_⟩
    rw [h23]
    decide +kernel
  · refine ⟨⟨6, by decide⟩, by decide, ?_⟩
    rw [h25]
    decide +kernel
  · refine ⟨⟨43, by decide⟩, by decide, ?_⟩
    rw [h26]
    decide +kernel
  · refine ⟨⟨34, by decide⟩, by decide, ?_⟩
    rw [h28]
    decide +kernel
  · refine ⟨⟨15, by decide⟩, by decide, ?_⟩
    rw [h29]
    decide +kernel
  · refine ⟨⟨32, by decide⟩, by decide, ?_⟩
    rw [h31]
    decide +kernel
  · refine ⟨⟨47, by decide⟩, by decide, ?_⟩
    rw [h32]
    decide +kernel
  · refine ⟨⟨18, by decide⟩, by decide, ?_⟩
    rw [h34]
    decide +kernel
  · refine ⟨⟨13, by decide⟩, by decide, ?_⟩
    rw [h35]
    decide +kernel
  · refine ⟨⟨10, by decide⟩, by decide, ?_⟩
    rw [h37]
    decide +kernel
  · refine ⟨⟨3, by decide⟩, by decide, ?_⟩
    rw [h38]
    decide +kernel
  · refine ⟨⟨26, by decide⟩, by decide, ?_⟩
    rw [h40]
    decide +kernel
  · refine ⟨⟨53, by decide⟩, by decide, ?_⟩
    rw [h41]
    decide +kernel
  · refine ⟨⟨30, by decide⟩, by decide, ?_⟩
    rw [h43]
    decide +kernel
  · refine ⟨⟨37, by decide⟩, by decide, ?_⟩
    rw [h44]
    decide +kernel
  · refine ⟨⟨40, by decide⟩, by decide, ?_⟩
    rw [h46]
    decide +kernel
  · refine ⟨⟨45, by decide⟩, by decide, ?_⟩
    rw [h47]
    decide +kernel
  · refine ⟨⟨20, by decide⟩, by decide, ?_⟩
    rw [h49]
    decide +kernel
  · refine ⟨⟨5, by decide⟩, by decide, ?_⟩
    rw [h50]
    decide +kernel
  · refine ⟨⟨42, by decide⟩, by decide, ?_⟩
    rw [h52]
    decide +kernel
  · refine ⟨⟨7, by decide⟩, by decide, ?_⟩
    rw [h53]
    decide +kernel
  · refine ⟨⟨16, by decide⟩, by decide, ?_⟩
    rw [h55]
    decide +kernel
  · refine ⟨⟨33, by decide⟩, by decide, ?_⟩
    rw [h56]
    decide +kernel
  · refine ⟨⟨14, by decide⟩, by decide, ?_⟩
    rw [h58]
    decide +kernel
  · refine ⟨⟨11, by decide⟩, by decide, ?_⟩
    rw [h59]
    decide +kernel
  · refine ⟨⟨54, by decide⟩, by decide, ?_⟩
    rw [h61]
    decide +kernel
  · refine ⟨⟨31, by decide⟩, by decide, ?_⟩
    rw [h62]
    decide +kernel
  · refine ⟨⟨46, by decide⟩, by decide, ?_⟩
    rw [h64]
    decide +kernel
  · refine ⟨⟨21, by decide⟩, by decide, ?_⟩
    rw [h65]
    decide +kernel
  · refine ⟨⟨8, by decide⟩, by decide, ?_⟩
    rw [h67]
    decide +kernel
  · refine ⟨⟨17, by decide⟩, by decide, ?_⟩
    rw [h68]
    decide +kernel
  · refine ⟨⟨12, by decide⟩, by decide, ?_⟩
    rw [h70]
    decide +kernel
  · refine ⟨⟨1, by decide⟩, by decide, ?_⟩
    rw [h71]
    decide +kernel
  · refine ⟨⟨22, by decide⟩, by decide, ?_⟩
    rw [h73]
    decide +kernel
  · refine ⟨⟨9, by decide⟩, by decide, ?_⟩
    rw [h74]
    decide +kernel
  · refine ⟨⟨2, by decide⟩, by decide, ?_⟩
    rw [h76]
    decide +kernel
  · refine ⟨⟨23, by decide⟩, by decide, ?_⟩
    rw [h77]
    decide +kernel
  · refine ⟨⟨24, by decide⟩, by decide, ?_⟩
    rw [h79]
    decide +kernel
  · refine ⟨⟨25, by decide⟩, by decide, ?_⟩
    rw [h80]
    decide +kernel
-- END GENERATED RESIDUE

theorem powerWitness (u : Nat) (unit : u%3≠0) :
    ∃ e : Nat, 1≤e ∧ e≤54 ∧ (2^e*u)%81=61 := by
  let r : Fin 81 := ⟨u%81,Nat.mod_lt _ (by decide)⟩
  have unitR : r.val%3≠0 := by dsimp [r]; omega
  obtain ⟨e,positive,modular⟩ := residueWitness r unitR
  refine ⟨e.val,positive,by have := e.isLt; omega,?_⟩
  simpa [r,Nat.mul_mod,Nat.mod_mod] using modular

private theorem powerOrbit (u k : Nat) : orbit (2^k*u) k=u := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have even : (2^(k+1)*u)%2=0 := by
      rw [show 2^(k+1)*u=2*(2^k*u) by rw [Nat.pow_succ]; ac_rfl]
      omega
    have step := shortcut_even even
    have value : shortcut (2^(k+1)*u)=2^k*u := by
      have eq : 2^(k+1)*u=2*(2^k*u) := by rw [Nat.pow_succ]; ac_rfl
      rw [eq] at step ⊢
      omega
    calc
      orbit (2^(k+1)*u) (k+1) = orbit (shortcut (2^(k+1)*u)) k := by
        rw [show k+1=1+k by omega,orbit_add]
        rfl
      _ = orbit (2^k*u) k := by rw [value]
      _ = u := ih

theorem convergeUnit_of_oddY
    (allY : ∀ a : Nat, a%2=1 → Converges (Y a))
    (u : Nat) (_positive : 0<u) (unit : u%3≠0) : Converges u := by
  obtain ⟨e,epos,_,emod⟩ := powerWitness u unit
  let a := (2^e*u)/81
  have affine : 2^e*u=81*a+61 := by dsimp [a]; omega
  have double : 2^e*u=2*(2^(e-1)*u) := by
    have poweq : 2^e=2^(e-1)*2 := by
      calc
        2^e = 2^((e-1)+1) := congrArg (fun k : Nat => 2^k) (by omega)
        _ = 2^(e-1)*2 := by rw [Nat.pow_succ]
    rw [poweq]
    ac_rfl
  have aOdd : a%2=1 := by omega
  have yOdd : (Y a)%2=1 := by unfold Y; omega
  have stepBook := shortcut_odd yOdd
  have step : shortcut (Y a)=2^(e-1)*u := by
    unfold Y at stepBook ⊢
    omega
  have path : orbit (Y a) e=u := by
    calc
      orbit (Y a) e = orbit (Y a) (1+(e-1)) := by congr 1; omega
      _ = orbit (shortcut (Y a)) (e-1) := by rw [orbit_add]; rfl
      _ = orbit (2^(e-1)*u) (e-1) := by rw [step]
      _ = u := powerOrbit u (e-1)
  have hc := (converges_shift (Y a) e).mpr (allY a aOdd)
  rwa [path] at hc

private theorem reachUnit :
    ∀ n : Nat, 0<n → ∃ k : Nat, 0<orbit n k ∧ orbit n k%3≠0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro positive
    by_cases even : n%2=0
    · have halfPos : 0<n/2 := by omega
      obtain ⟨k,hpos,hunit⟩ := ih (n/2) (by omega) halfPos
      have step : shortcut n=n/2 := by
        simp only [shortcut,if_neg (show n%2≠1 by omega)]
      have orbitStep : orbit n (k+1)=orbit (n/2) k := by
        rw [show k+1=1+k by omega,orbit_add]
        simp [orbit,step]
      exact ⟨k+1,by rw [orbitStep]; exact hpos,by rw [orbitStep]; exact hunit⟩
    by_cases unit : n%3≠0
    · exact ⟨0,by simpa [orbit] using positive,by simpa [orbit] using unit⟩
    · have odd : n%2=1 := by omega
      have stepBook := shortcut_odd odd
      have stepPositive : 0<shortcut n := by omega
      have stepUnit : shortcut n%3≠0 := by omega
      exact ⟨1,by simpa [orbit] using stepPositive,
        by simpa [orbit] using stepUnit⟩

theorem allPositive_of_oddY
    (allY : ∀ a : Nat, a%2=1 → Converges (Y a)) : Collatz := by
  intro n positive
  obtain ⟨k,hpos,hunit⟩ := reachUnit n positive
  exact (converges_shift n k).mp (convergeUnit_of_oddY allY (orbit n k) hpos hunit)

theorem collatz_iff_hybrid : Collatz ↔ HybridOdd := by
  constructor
  · intro all a odd no13
    have hy : Converges (Y a) := all (Y a) (by unfold Y; omega)
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _
      exact hy
    · intro _ _ _
      exact hy
    · intro _ _
      exact hy
  · intro hybrid
    exact allPositive_of_oddY (allOddY_of_hybrid hybrid)

theorem collatz_iff_exterior : Collatz ↔ ExteriorOddY := by
  constructor
  · intro all a odd no13
    exact all (Y a) (by unfold Y; omega)
  · intro exterior
    apply collatz_iff_hybrid.mpr
    intro a odd no13
    have hy := exterior a odd no13
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _
      exact hy
    · intro _ _ _
      exact hy
    · intro _ _
      exact hy

end LabelsOdd
