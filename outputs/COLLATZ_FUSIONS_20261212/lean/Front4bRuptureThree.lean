import Front4bU3Switch

namespace CollatzCharacterBridge.Front4bRuptureThree

open StagedCylinder (Segment compose cast_segment shifted_segment)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open A2CertifiedLanding (PaidMeeting)
open A2FirstCrossingFusion (Paid)
open A2BoundedReducer (RemainingBelow)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

def seed (u : Nat) := 2783363208444608881479+3*2^70*u
def pivot (u : Nat) := 117403304922675574978919+2^12*3^41*u
def cut (u : Nat) := 376114786912926976287449+2*3^49*u
def cutCost : Nat := 309255469424634457371769

theorem cutHistory (u : Nat) : Segment (seed u) (cut u) 48 69 cutCost := by
  have h := (Front4bU3Switch.historicalThreeGrowth u).2.1
  change Segment (787157075983704903+3*2^59*(1609+2048*u))
    (376114786912926976287449+2*3^49*u) 48 69 309255469424634457371769 at h
  exact cast_segment h (by dsimp [seed]; omega) rfl

theorem cutBounds (u : Nat) :
    1<seed u ∧ 2*seed u+1<pivot u ∧ 135*seed u<cut u ∧ cut u<136*seed u ∧
      cut u%27=20 ∧ cut u%2=1 := by
  dsimp [seed,pivot,cut]
  omega

private theorem endpointData {V Z j s b : Nat} (vp : 0<V) (vo : V%2=1)
    (tail : Segment V Z j s b) : 0<Z ∧ Z%2=1 := by
  rw [←A2Header.physical_endpoint tail.physical]
  exact ⟨orbit_pos V vp j,orbit_odd V vo j⟩

/-- Price a pure valuation-one source at the same physical terminal. -/
theorem paidOnes {N Z j S B r v : Nat}
    (nonzero : 1≤r) (positive : 0<v) (phase : Z+1=2*3^r*v)
    (price : 2^(r+1)*v<N+1) (origin : Segment N Z j S B) :
    let w := 2^(r+1)*v-1
    0<w ∧ w%2=1 ∧ w<N ∧ Segment w Z r r (3^r-2^r) ∧ PaidMeeting N := by
  let w := 2^(r+1)*v-1
  have twoPow : 2^(r+1)*v=2*(2^r*v) := by rw [Nat.pow_succ]; ac_rfl
  have d : 2≤(2:Nat)^r := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) nonzero
  have low := Nat.mul_le_mul_right v d
  have wp : 0<w := by dsimp [w]; omega
  have wo : w%2=1 := by dsimp [w]; omega
  have wl : w<N := by dsimp [w]; omega
  have ⟨endp,run⟩ := FixedSourceRun.ones_prefix r v positive
  have same : orbit w r=Z := by dsimp [w]; rw [endp]; omega
  have source := A2HalfAdaptive.ones_segment w r wp wo run
  rw [same] at source
  exact ⟨wp,wo,wl,source,⟨w,Z,j,S,B,r,r,_,wp,wo,wl,
    same ▸ orbit_pos w wp r,same ▸ orbit_odd w wo r,origin,source⟩⟩

private theorem positiveCofactor {Z m v : Nat} (split : Z+1=m*v) : 0<v := by
  apply Nat.pos_of_ne_zero
  intro zero
  simp [zero] at split

private theorem factorThree {Z : Nat} (dz : Z%27=26) (odd : Z%2=1) :
    Z+1=54*((Z+1)/54) := by omega

private theorem factorTwo {Z : Nat} (dz : Z%9=8) (odd : Z%2=1) :
    Z+1=18*((Z+1)/18) := by omega

private theorem factorOne {Z : Nat} (dz : Z%3=2) (odd : Z%2=1) :
    Z+1=6*((Z+1)/6) := by omega

private theorem priceSeven {N Y Z v : Nat} (cap : Y<136*N)
    (book : 128*Z=3*Y+1) (split : Z+1=54*v) : 16*v<N+1 := by omega

private theorem priceLowOdd {N Y Z v : Nat} (cap : Y<136*N)
    (book : 1024*Z≤9*Y+35) (split : Z+1=6*v) : 4*v<N+1 := by omega

private theorem priceLowEven {N Y Z v : Nat} (cap : Y<136*N)
    (book : 2048*Z≤27*Y+121) (split : Z+1=18*v) : 8*v<N+1 := by omega

private theorem priceLowSix {N Y Z v : Nat} (cap : Y<136*N)
    (book : 8192*Z=81*Y+2395) (split : Z+1=6*v) : 4*v<N+1 := by omega

private theorem sevenPrice {N Y Z j S B : Nat} (cap : Y<136*N) (phase : Y%27=20)
    (odd : Y%2=1) (origin : Segment N Y j S B) (edge : Segment Y Z 1 7 1) :
    PaidMeeting N := by
  have book : 128*Z=3*Y+1 := edge.book
  have ⟨zp,zo⟩ := endpointData (by omega) odd edge
  have modEq : (128*Z)%27=7 := by
    rw [book,Nat.add_mod (3*Y) 1 27,Nat.mul_mod 3 Y 27,phase]
  have dz : Z%27=26 := by
    have h := congrArg (fun n : Nat => (23*n)%27) modEq
    change (23*((128*Z)%27))%27=26 at h
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,←Nat.mod_mul_mod (23*128) Z 27] at h
    simpa using h
  let v := (Z+1)/54
  have split : Z+1=54*v := factorThree dz zo
  have vp : 0<v := positiveCofactor split
  have wl : 16*v<N+1 := priceSeven cap book split
  exact (paidOnes (r:=3) (by decide) vp split wl (compose origin edge)).2.2.2.2

/-- At the next physical return, seven pays, eight feeds A2, and nine or more descends. -/
theorem highContinuation {u Z a : Nat} (high : 7≤a) (edge : Segment (cut u) Z 1 a 1) :
    Segment (seed u) Z 49 (69+a) 928356704084262077767019 ∧
      ((a=7 ∧ PaidMeeting (seed u)) ∨
       (a=8 ∧ (Paid (seed u) ∨ RemainingBelow (seed u) (pivot u))) ∨
       (9≤a ∧ Z<seed u)) := by
  obtain ⟨big,piv,lo,cap,phase,odd⟩ := cutBounds u
  have live : 0<cut u := by omega
  have ⟨zp,zo⟩ := endpointData live odd edge
  have origin := cutHistory u
  have full : Segment (seed u) Z 49 (69+a) 928356704084262077767019 := compose origin edge
  refine ⟨full,?_⟩
  by_cases seven : a=7
  · subst a
    exact Or.inl ⟨rfl,sevenPrice cap phase odd origin edge⟩
  by_cases eight : a=8
  · subst a
    have eq : 256*Z=3*cut u+1 := edge.book
    have inside : Z<2*seed u+1 := by omega
    have below : Z<pivot u := Nat.lt_trans inside piv
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    rcases A2CertifiedLanding.reduce_window_certified big full zp zo inside with d | m | r
    · exact Or.inl (Or.inl d)
    · exact Or.inl (Or.inr m)
    · exact Or.inr (A2BoundedReducer.remaining_strict r below)
  · have a9 : 9≤a := by omega
    have p : (512:Nat)≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) a9
    have book : 2^a*Z=3*cut u+1 := edge.book
    have lt : 2^a*Z<512*seed u := by rw [book]; omega
    exact Or.inr (Or.inr ⟨a9,Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right (seed u) p))⟩)

/-- For an arbitrary actual run of ones and its rupture, retain the complete
history and test descent or the A2 height window by exact integer inequalities. -/
theorem runBudget {u h a Z : Nat}
    (tail : Segment (cut u) Z (h+1) (h+a) (3^(h+1)-2^(h+1))) :
    let C := 3^(h+1)*cutCost+2^69*(3^(h+1)-2^(h+1))
    Segment (seed u) Z (48+(h+1)) (69+(h+a)) C ∧
      (Z<seed u ↔ 3^(48+(h+1))*seed u+C<2^(69+(h+a))*seed u) ∧
      (Z<2*seed u+1 ↔ 3^(48+(h+1))*seed u+C<2^(69+(h+a))*(2*seed u+1)) := by
  dsimp only
  have full := compose (cutHistory u) tail
  refine ⟨full,?_,?_⟩
  all_goals
    rw [←full.book]
    exact ⟨fun hlt => Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide)),
      fun hlt => Nat.lt_of_mul_lt_mul_left hlt⟩

private theorem lowOdd {u Z C : Nat} (cost : C=5 ∨ C=11 ∨ C=35)
    (tail : Segment (cut u) Z 2 10 C) : PaidMeeting (seed u) := by
  obtain ⟨_,_,lo,cap,_,odd⟩ := cutBounds u
  have ⟨zp,zo⟩ := endpointData (by omega) odd tail
  have book : 1024*Z=9*cut u+C := tail.book
  have modEq := congrArg (fun n : Nat => n%3) book
  change (1024*Z)%3=(9*cut u+C)%3 at modEq
  rw [Nat.mul_mod 1024 Z 3,Nat.add_mod (9*cut u) C 3,Nat.mul_mod 9 (cut u) 3] at modEq
  have dz : Z%3=2 := by rcases cost with c|c|c <;> omega
  let v := (Z+1)/6
  have split : Z+1=6*v := factorOne dz zo
  have vp : 0<v := positiveCofactor split
  have ci : C≤35 := by rcases cost with c|c|c <;> rw [c] <;> decide
  have wl : 4*v<seed u+1 := priceLowOdd cap
    (book.symm ▸ Nat.add_le_add_left ci (9*cut u)) split
  exact (paidOnes (r:=1) (by decide) vp split wl (compose (cutHistory u) tail)).2.2.2.2

private theorem lowEven {u Z C : Nat} (cost : C=85 ∨ C=121)
    (tail : Segment (cut u) Z 3 11 C) : PaidMeeting (seed u) := by
  obtain ⟨_,_,lo,cap,_,odd⟩ := cutBounds u
  have ⟨zp,zo⟩ := endpointData (by omega) odd tail
  have book : 2048*Z=27*cut u+C := tail.book
  have modEq := congrArg (fun n : Nat => n%9) book
  change (2048*Z)%9=(27*cut u+C)%9 at modEq
  rw [Nat.mul_mod 2048 Z 9,Nat.add_mod (27*cut u) C 9,Nat.mul_mod 27 (cut u) 9] at modEq
  have dz : Z%9=8 := by rcases cost with c|c <;> omega
  let v := (Z+1)/18
  have split : Z+1=18*v := factorTwo dz zo
  have vp : 0<v := positiveCofactor split
  have ci : C≤121 := by rcases cost with c|c <;> rw [c] <;> decide
  have wl : 8*v<seed u+1 := priceLowEven cap
    (book.symm ▸ Nat.add_le_add_left ci (27*cut u)) split
  exact (paidOnes (r:=2) (by decide) vp split wl (compose (cutHistory u) tail)).2.2.2.2

private theorem lowSix {u Z : Nat}
    (tail : Segment (cut u) Z 4 13 2395) : PaidMeeting (seed u) := by
  obtain ⟨_,_,lo,cap,_,odd⟩ := cutBounds u
  have ⟨zp,zo⟩ := endpointData (by omega) odd tail
  have book : 8192*Z=81*cut u+2395 := tail.book
  have modEq := congrArg (fun n : Nat => n%3) book
  change (8192*Z)%3=(81*cut u+2395)%3 at modEq
  rw [Nat.mul_mod 8192 Z 3,Nat.add_mod (81*cut u) 2395 3,
    Nat.mul_mod 81 (cut u) 3] at modEq
  have dz : Z%3=2 := by omega
  let v := (Z+1)/6
  have split : Z+1=6*v := factorOne dz zo
  have vp : 0<v := positiveCofactor split
  have wl : 4*v<seed u+1 := priceLowSix cap book split
  exact (paidOnes (r:=1) (by decide) vp split wl (compose (cutHistory u) tail)).2.2.2.2

private theorem cylinder {u0 Z j D C : Nat} (v : Nat) (base : Segment (cut u0) Z j D C) :
    Segment (cut (u0+2^D*v)) (Z+2*3^(49+j)*v) j D C := by
  apply cast_segment (shifted_segment base 0 49 v)
  · simp only [StagedCylinder.offset,cut,Nat.add_zero,Nat.pow_succ 2 D,Nat.mul_add]
    ac_rfl
  · simp only [StagedCylinder.offset,Nat.reduceAdd,Nat.reducePow]

/-- Six realized progressions pay, one for each low next valuation.
The proofs construct the original segments before pricing their sources. -/
theorem selectedLowCaptures (v : Nat) :
    PaidMeeting (seed (23+1024*v)) ∧ PaidMeeting (seed (804+2048*v)) ∧
    PaidMeeting (seed (414+1024*v)) ∧ PaidMeeting (seed (1586+2048*v)) ∧
    PaidMeeting (seed (954+1024*v)) ∧ PaidMeeting (seed (3594+8192*v)) := by
  have t1 : Segment (cut 23) 100053667366886718786017 2 10 5 :=
    compile_word [1,9] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have t2 : Segment (cut 804) 5077917371642158053243557 3 11 85 :=
    compile_word [2,4,5] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have t3 : Segment (cut 414) 1744769174324978684855357 2 10 11 :=
    compile_word [3,7] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have t4 : Segment (cut 1586) 10012063892516433951451577 3 11 121 :=
    compile_word [4,2,5] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have t5 : Segment (cut 954) 4016243276006231016511223 2 10 35 :=
    compile_word [5,5] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have t6 : Segment (cut 3594) 17011381244753897717682389 4 13 2395 :=
    compile_word [6,2,2,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact ⟨lowOdd (by decide) (cylinder v t1),lowEven (by decide) (cylinder v t2),
    lowOdd (by decide) (cylinder v t3),lowEven (by decide) (cylinder v t4),
    lowOdd (by decide) (cylinder v t5),lowSix (cylinder v t6)⟩

/-- A physical progression realizes the three-ones source at the next cut. -/
theorem sevenCylinder (v : Nat) : PaidMeeting (seed (42+128*v)) := by
  have base : Segment (cut 42) 479935744741049987387213 1 7 1 :=
    compile_word [7] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  let u := 42+128*v
  obtain ⟨_,_,_,cap,phase,odd⟩ := cutBounds u
  exact sevenPrice cap phase odd (cutHistory u) (cylinder v base)


/-- The original residue u=0 extends to an infinite physical descent
progression, even though its first valuation is only two. -/
theorem baseDescent (v : Nat) :
    let u := 1048576*v
    let Z := 784457243898936555043+2*3^56*v
    Segment (seed u) Z 55 89 745881509570982877571990963 ∧ Z<seed u := by
  let u := 1048576*v
  let Z := 784457243898936555043+2*3^56*v
  have base : Segment (cut 0) 784457243898936555043 7 20 117805 :=
    compile_word [2,1,5,3,2,3,4] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have tail : Segment (cut u) Z 7 20 117805 := by
    simpa only [u,Z,Nat.zero_add,Nat.reduceAdd,Nat.reducePow] using cylinder v base
  have book : 1048576*Z=2187*cut u+117805 := tail.book
  have cap := (cutBounds u).2.2.2.1
  have below : Z<seed u := by omega
  exact ⟨compose (cutHistory u) tail,below⟩


private theorem sixTotals {N Z k A : Nat} (big : 1<N)
    (lo : 3645*N<A) (hi : A<3672*N+713) (book : 2^(6+k)*Z=A) :
    (Z<2*N+1 ↔ 5≤k) ∧ (Z<N ↔ 6≤k) := by
  have paid : 2^(6+k)*Z<4096*N := by rw [book]; omega
  constructor
  · constructor
    · intro win
      by_cases h : 5≤k
      · exact h
      · have p : (2:Nat)^(6+k)≤1024 :=
          Nat.pow_le_pow_right (by decide) (show 6+k≤10 by omega)
        have z := Nat.mul_le_mul_right Z p
        omega
    · intro h
      have p : (2048:Nat)≤2^(6+k) :=
        Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 11≤6+k by omega)
      have scaled : 2^(6+k)*Z<2048*(2*N) := by omega
      have z : Z<2*N := Nat.lt_of_mul_lt_mul_left
        (Nat.lt_of_lt_of_le scaled (Nat.mul_le_mul_right (2*N) p))
      omega
  · constructor
    · intro win
      by_cases h : 6≤k
      · exact h
      · have p : (2:Nat)^(6+k)≤2048 :=
          Nat.pow_le_pow_right (by decide) (show 6+k≤11 by omega)
        have z := Nat.mul_le_mul_right Z p
        omega
    · intro h
      have p : (4096:Nat)≤2^(6+k) :=
        Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 12≤6+k by omega)
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le paid (Nat.mul_le_mul_right N p))

private theorem sixNumerator {N Y D : Nat} (lo : 135*N<Y) (hi : Y<136*N) (cap : D≤512) :
    3645*N < 27*Y+201+D ∧ 27*Y+201+D < 3672*N+713 := by omega

/-- The physical (6,b,c) connector has exact A2 and descent thresholds. -/
theorem sixConnector {u Q R Z b c : Nat} (small : b≤3)
    (six : Segment (cut u) Q 1 6 1) (second : Segment Q R 1 b 1)
    (third : Segment R Z 1 c 1) :
    Segment (seed u) Z 51 (69+(6+(b+c)))
      (27*cutCost+2^69*(201+2^(6+b))) ∧
    (Z<2*seed u+1 ↔ 5≤b+c) ∧ (Z<seed u ↔ 6≤b+c) := by
  have tail : Segment (cut u) Z 3 (6+(b+c)) (201+2^(6+b)) := by
    simpa only [Nat.add_assoc,Nat.pow_one,Nat.mul_one,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
      using compose (compose six second) third
  obtain ⟨big,_,lo,cap,_,_⟩ := cutBounds u
  have pow : (2:Nat)^(6+b)≤512 :=
    Nat.pow_le_pow_right (by decide) (show 6+b≤9 by omega)
  obtain ⟨lower,upper⟩ := sixNumerator lo cap pow
  have book : 2^(6+(b+c))*Z=27*cut u+201+2^(6+b) := by
    simpa only [Nat.add_assoc,Nat.reducePow] using tail.book
  have margins := sixTotals (k:=b+c) big lower upper book
  exact ⟨compose (cutHistory u) tail,margins⟩

/-- A first six and second three already land in the certified Front4b
window, with the original seed and strictly below the earlier pivot. -/
theorem sixThenThree {u Q R : Nat} (six : Segment (cut u) Q 1 6 1)
    (three : Segment Q R 1 3 1) :
    Segment (seed u) R 50 78 2822849044115743395010625 ∧
      Front4bB8Weak.Outcome (seed u) (pivot u) := by
  have tail : Segment (cut u) R 2 9 67 := compose six three
  have full : Segment (seed u) R 50 78 2822849044115743395010625 :=
    compose (cutHistory u) tail
  obtain ⟨_,_,lo,cap,_,odd⟩ := cutBounds u
  have ⟨pos,ro⟩ := endpointData (by omega) odd tail
  have book : 512*R=9*cut u+67 := tail.book
  have width : R<3*seed u := by omega
  have anchor : 3*seed u<pivot u := by dsimp [seed,pivot]; omega
  have large : 32≤seed u := by dsimp [seed]; omega
  exact ⟨full,Front4bB8Weak.consumeUnderThree large
    (Nat.lt_trans width anchor) width pos ro full⟩

end CollatzCharacterBridge.Front4bRuptureThree
