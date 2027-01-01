import Front4bClockActivation
import Front4bRowC7

namespace CollatzCharacterBridge.Front4bQ81C7Next

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed crossedPoint)
open A2FirstCrossingFusion (Admitted Paid HitsBelow reduce_first_crossing)
open A2CertifiedLanding (Descended)
open Front4bB8Weak (Outcome consumeUnderThree)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open Front4bWideOverrun (Progress)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

abbrev B67 : Nat := 677047071484089005964240819838363
abbrev X (t : Nat) : Nat := crossedPoint t

theorem xAffine (t : Nat) :
    X t=247580920999470859436225352609703+370837852591591348343047701642348*t := by
  have book : 256*X t=243*Front4bRowC7.startPoint t+283 := (Front4bRowC7.firstC7 t).2.2.2.1.book
  simp only [Front4bRowEven.pivot,Front4bS29Landing.landing,P5CompensationMeetings.Affine.at,
    Front4bRowC7.parameter,Nat.mul_add,Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] at book
  omega

private theorem seedAffine (t : Nat) :
    seed t=216656961619972678638218971171967+324518553658426726783156020576256*t := by
  simp only [Front4bRowC7.seed,Front4bRowEven.originalSeedFormula,Front4bRowC7.parameter,
    Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
  omega

theorem pivotHistory (t : Nat) :
    2048≤seed t ∧ seed t<X t ∧ 6*X t<7*seed t ∧ X t%4=3 ∧
      Segment (seed t) (X t) 67 106 B67 := by
  have book : Segment (seed t) (X t) 67 106 B67 := (Front4bRowC7.firstC7 t).2.2.2.2
  have bounds : 2048≤seed t ∧ 6*X t<7*seed t ∧ X t%4=3 := by
    rw [xAffine t,seedAffine t]
    omega
  exact ⟨bounds.1,(Front4bRowC7.firstC7 t).1,bounds.2.1,bounds.2.2,book⟩

/-- In the weak case the original A2 split can exhibit the actual
first landing X, with its own book. The strong case pays there. -/
theorem actualPivot (t : Nat) : Paid (seed t) ∨ Admitted (seed t) (X t) 67 106 B67 := by
  obtain ⟨large,above,high,phase,history⟩ := pivotHistory t
  have odd : X t%2=1 := by omega
  obtain ⟨r,b,run,live,factor⟩ := A2HalfAdaptive.first_break (X t) odd
  cases r with
  | zero =>
    change 3*X t+1=2^b*orbit (X t) 1 at factor
    have pow : 4∣(2:Nat)^b := Nat.pow_dvd_pow 2 live
    have divides : 4∣3*X t+1 := by rw [factor]; exact Nat.dvd_trans pow (Nat.dvd_mul_right _ _)
    have residue := Nat.mod_eq_zero_of_dvd divides
    omega
  | succ r =>
    by_cases two : b=2
    · rw [two] at factor
      exact Or.inr ⟨by omega,odd,by omega,history,r+1,by omega,run,factor⟩
    · obtain ⟨wp,wo,low,main,source⟩ :=
        A2HalfAdaptive.history_capture history (by omega) odd (by omega) run (by omega) factor
      exact Or.inl (Or.inr ⟨_,_,_,_,_,_,_,_,wp,wo,low,orbit_pos _ (by omega) _,
        orbit_odd _ odd _,main,source⟩)

private theorem next (x : Nat) (xp : 0<x) (xo : x%2=1) :
    ∃ a, 1≤a ∧ Segment x (step x) 1 a 1 := by
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor x xo
  exact ⟨a,live,P5R3S5.step_segment x a xp xo live factor⟩

private theorem finalBits {x y k s B : Nat} (path : Segment x y k s B) (n : 0<k) :
    0<y ∧ y%2=1 := by
  have align := A2Header.physical_endpoint path.physical
  rw [show k=k-1+1 by omega,orbit_add] at align
  rw [←align]
  exact ⟨step_pos _,step_odd _⟩

private theorem underPivot {t Q k R C : Nat} (tail : Segment (X t) Q k R C) (kPos : 0<k)
    (below : Q<X t) : Outcome (seed t) (X t) := by
  obtain ⟨large,_,high,_,prior⟩ := pivotHistory t
  have bits := finalBits tail kPos
  exact consumeUnderThree (by omega) below (by omega) bits.1 bits.2 (compose prior tail)

private theorem descAt {t Q k R C : Nat} (tail : Segment (X t) Q k R C) (kPos : 0<k)
    (below : Q<seed t) : Descended (seed t) := by
  have bits := finalBits tail kPos
  exact ⟨Q,_,_,_,bits.1,bits.2,below,compose (pivotHistory t).2.2.2.2 tail⟩

/-- For u=938 mod 1024 the real word from the admitted X starts (1,2). -/
theorem oneTwo938 (h : Nat) : ∃ Q, Segment (X (3+4*h)) Q 2 3 5 := by
  let t := 3+4*h
  have phase : X t%16=11 := by rw [xAffine t]; dsimp only [t]; omega
  let Q := (9*X t+5)/8
  have book : 8*Q=9*X t+5 := by dsimp only [Q]; omega
  change ∃ U, Segment (X t) U 2 3 5
  exact ⟨Q,compile_word [1,2] (by omega) (by omega) (by omega) (by omega)
    (by simp [ValWord]) book⟩

private theorem directAfterPair {t Y Z a : Nat} (pre : Segment (X t) Y 2 3 5)
    (last : Segment Y Z 1 a 1) (strong : 2≤a) : Descended (seed t) := by
  have high := (pivotHistory t).2.2.1
  have large := (pivotHistory t).1
  have whole : Segment (X t) Z 3 (3+a) 23 := compose pre last
  have edge : 2^(3+a)*Z=27*X t+23 := whole.book
  have scale := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show 5≤3+a by omega))
  change 32*Z≤2^(3+a)*Z at scale
  rw [edge] at scale
  exact descAt whole (by decide) (by omega)

private theorem directAfter121 {t Z U a : Nat} (pre : Segment (X t) Z 3 4 23)
    (last : Segment Z U 1 a 1) (strong : 3≤a) : Descended (seed t) := by
  have high := (pivotHistory t).2.2.1
  have large := (pivotHistory t).1
  have whole : Segment (X t) U 4 (4+a) 85 := compose pre last
  have edge : 2^(4+a)*U=81*X t+85 := whole.book
  have scale := Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show 7≤4+a by omega))
  change 128*U≤2^(4+a)*U at scale
  rw [edge] at scale
  exact descAt whole (by decide) (by omega)

private theorem after121Pair {t Z Y U c d : Nat} (pre : Segment (X t) Z 3 4 23)
    (first : Segment Z Y 1 c 1) (last : Segment Y U 1 d 1) (weak : c≤2)
    (strong : 4≤c+d) : Segment (X t) U 5 (4+c+d) (255+2^(4+c)) ∧ Outcome (seed t) (X t) := by
  have whole : Segment (X t) U 5 (4+c+d) (255+2^(4+c)) := by
    simpa only [Nat.mul_one] using compose (compose pre first) last
  have edge : 2^(4+c+d)*U=243*X t+(255+2^(4+c)) := whole.book
  have cap : 2^(4+c)≤64 := Nat.pow_le_pow_right (by decide) (show 4+c≤6 by omega)
  have large := (pivotHistory t).1
  have above := (pivotHistory t).2.1
  have high := (pivotHistory t).2.2.1
  by_cases direct : 5≤c+d
  · have scale := Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (show 9≤4+c+d by omega))
    change 512*U≤2^(4+c+d)*U at scale
    rw [edge] at scale
    exact ⟨whole,Or.inl (Or.inl (descAt whole (by decide) (by omega)))⟩
  have b : c+d=4 := by omega
  rw [Nat.add_assoc,b] at edge
  change 256*U=243*X t+(255+2^(4+c)) at edge
  exact ⟨whole,underPivot whole (by decide) (by omega)⟩

/-- The first genuinely unresolved continuations in the u=938 split. -/
def Weak938 (t : Nat) : Prop :=
  ∃ Z Y U c d, 1≤c ∧ 1≤d ∧ c+d≤3 ∧
    Segment (X t) Z 3 4 23 ∧ Segment Z Y 1 c 1 ∧ Segment Y U 1 d 1

theorem classify938 (h : Nat) :
    Outcome (seed (3+4*h)) (X (3+4*h)) ∨ Weak938 (3+4*h) := by
  obtain ⟨Y,pre⟩ := oneTwo938 h
  have yb := finalBits pre (by decide)
  obtain ⟨a,live,after⟩ := next Y yb.1 yb.2
  by_cases strong : 2≤a
  · exact Or.inl (Or.inl (Or.inl (directAfterPair pre after strong)))
  have lone : a=1 := by omega
  rw [lone] at after
  have lead : Segment (X (3+4*h)) (step Y) 3 4 23 := compose pre after
  obtain ⟨c,clive,first⟩ := next (step Y) (step_pos _) (step_odd _)
  by_cases high : 3≤c
  · exact Or.inl (Or.inl (Or.inl (directAfter121 lead first high)))
  obtain ⟨d,dlive,last⟩ := next (step (step Y)) (step_pos _) (step_odd _)
  by_cases paid : 4≤c+d
  · exact Or.inl (after121Pair lead first last (by omega) paid).2
  · exact Or.inr ⟨_,_,_,c,d,clive,dlive,by omega,lead,first,last⟩

/-- This refinement records a real local transition to the new A2
pivot, its exact composed book and the strict current rank. -/
def ExactA2Hop (t Q k R C : Nat) : Prop :=
  Segment (X t) Q k R C ∧ Q-seed t<X t-seed t ∧
    Admitted (seed t) Q (67+k) (106+R) (3^k*B67+2^106*C)

private theorem hopOfPhase {t Q C : Nat} (path : Segment (X t) Q 5 8 C)
    (above : seed t≤Q) (below : Q<X t) (phase : Q%16=11) :
    ExactA2Hop t Q 5 8 C := by
  obtain ⟨large,_,high,_,history⟩ := pivotHistory t
  let y := (3*Q+1)/2
  let z := (9*Q+5)/8
  have e1 : 2*y=3*Q+1 := by dsimp only [y]; omega
  have e2 : 4*z=3*y+1 := by dsimp only [y,z]; omega
  have one : Segment Q y 1 1 1 := compile_word [1] (by omega) (by omega)
    (by dsimp only [y]; omega) (by dsimp only [y]; omega) (by simp [ValWord]) e1
  have two : Segment y z 1 2 1 := compile_word [2] (by dsimp only [y]; omega)
    (by dsimp only [y]; omega) (by dsimp only [z]; omega) (by dsimp only [z]; omega)
    (by simp [ValWord]) e2
  have o1 : orbit Q 1=y := A2Header.physical_endpoint one.physical
  have o2 : orbit Q 2=z := A2Header.physical_endpoint (compose one two).physical
  have run : FixedSourceRun.Ones Q 1 := by
    intro i hi
    have iz : i=0 := by omega
    subst i
    change 3*Q+1=2*orbit Q 1
    rw [o1,e1]
  have factor : 3*orbit Q 1+1=4*orbit Q 2 := by rw [o1,o2,e2]
  exact ⟨path,Nat.sub_lt_sub_right above below,above,by omega,by omega,
    compose history path,1,by decide,run,factor⟩

theorem readmit938_11 {h : Nat} (residue : h%256=11) :
    ∃ Q, ExactA2Hop (3+4*h) Q 5 8 319 := by
  let t := 3+4*h
  have dyadic : X t%4096=1915 := by rw [xAffine t]; dsimp only [t]; omega
  let Q := (243*X t+319)/256
  have book : 256*Q=243*X t+319 := by dsimp only [Q]; omega
  have phase : Q%16=11 := by omega
  obtain ⟨large,old,high,_,_⟩ := pivotHistory t
  have path : Segment (X t) Q 5 8 319 := compile_word [1,2,1,2,2]
    (by omega) (by omega) (by omega) (by omega) (by simp [ValWord]) book
  have oldBook : 2^106*X t=3^67*seed t+B67 := (pivotHistory t).2.2.2.2.book
  have xLower : 256*seed t<243*X t := by omega
  change ∃ U, ExactA2Hop t U 5 8 319
  exact ⟨Q,hopOfPhase path (by omega) (by omega) phase⟩

theorem readmit938_205 {h : Nat} (residue : h%256=205) :
    ∃ Q, ExactA2Hop (3+4*h) Q 5 8 287 := by
  let t := 3+4*h
  have dyadic : X t%4096=3803 := by rw [xAffine t]; dsimp only [t]; omega
  let Q := (243*X t+287)/256
  have book : 256*Q=243*X t+287 := by dsimp only [Q]; omega
  have phase : Q%16=11 := by omega
  obtain ⟨large,old,high,_,_⟩ := pivotHistory t
  have oldBook : 2^106*X t=3^67*seed t+B67 := (pivotHistory t).2.2.2.2.book
  have xLower : 256*seed t<243*X t := by omega
  have path : Segment (X t) Q 5 8 287 := compile_word [1,2,1,1,3]
    (by omega) (by omega) (by omega) (by omega) (by simp [ValWord]) book
  change ∃ U, ExactA2Hop t U 5 8 287
  exact ⟨Q,hopOfPhase path (by omega) (by omega) phase⟩

end CollatzCharacterBridge.Front4bQ81C7Next
