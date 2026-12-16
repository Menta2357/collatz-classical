import Front4bShortBankU3

namespace CollatzCharacterBridge.Front4bU3Switch

open StagedCylinder (Segment compose cast_segment shifted_segment)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open A2CertifiedLanding (PaidMeeting)

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def heightRank (x : Nat) : Nat := 1631*x-7993

theorem liftRank (q : Nat) :
    heightRank (3*q+2)=3*Front4bShortBankU3.renewalRank q := by
  unfold heightRank Front4bShortBankU3.renewalRank
  omega

private theorem rankComparison {X Y : Nat} (x : 5≤X) (y : 5≤Y) :
    heightRank Y<heightRank X ↔ Y<X := by unfold heightRank; omega

/-- Compare a physical change of word against the same rank and retain the absolute ledger. -/
theorem switchRankCriterion {N X Q Y j S B k h a : Nat}
    (x : 5≤X) (y : 5≤Y) (origin : Segment N X j S B)
    (bank : Segment X Q (4*k) (5*k) (Front4bShortBank.additive k))
    (rupture : Segment Q Y (h+1) (h+a) (3^(h+1)-2^(h+1))) :
    let l := 4*k+(h+1)
    let d := 5*k+(h+a)
    let c := 3^(h+1)*Front4bShortBank.additive k+2^(5*k)*(3^(h+1)-2^(h+1))
    Segment N Y (j+l) (S+d) (3^l*B+2^S*c) ∧
      (heightRank Y<heightRank X ↔ 3^l*X+c<2^d*X) := by
  dsimp only
  have tail := compose bank rupture
  refine ⟨compose origin tail,?_⟩
  rw [rankComparison x y,←tail.book]
  exact ⟨fun hlt => Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide)),
    fun hlt => Nat.lt_of_mul_lt_mul_left hlt⟩

/-- For one short bank followed by three ones, five is the exact valuation threshold. -/
theorem threeOnesThreshold {X Y a : Nat} (x : 5≤X) (y : 5≤Y)
    (tail : Segment X Y 8 (8+a) 7993) :
    heightRank Y<heightRank X ↔ 5≤a := by
  have book : 2^(8+a)*Y=6561*X+7993 := tail.book
  rw [rankComparison x y]
  constructor
  · intro h
    by_cases high : 5≤a
    · exact high
    · have power : (2:Nat)^(8+a)≤4096 :=
        Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 8+a≤12 by omega)
      have le := Nat.mul_le_mul_right Y power
      omega
  · intro high
    have power : (8192:Nat)≤2^(8+a) :=
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 13≤8+a by omega)
    have lt : 2^(8+a)*Y<8192*X := by rw [book]; omega
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right X power))

private theorem endpoints {X Y j S B : Nat} (p : 0<X) (o : X%2=1)
    (tail : Segment X Y j S B) : 0<Y ∧ Y%2=1 := by
  rw [←A2Header.physical_endpoint tail.physical]
  exact ⟨orbit_pos X p j, orbit_odd X o j⟩

/-- The Weaver inverse exchange has a short-bank source for this physical suffix. -/
theorem threeOnesCapture {N Y Z j S B : Nat}
    (height : Y<2*N+1) (origin : Segment N Y j S B)
    (suffix : Segment Y Z 4 6 65) :
    let w := (Y-1)/2
    0<w ∧ w%2=1 ∧ w<N ∧ Segment w Z 4 5 73 ∧ PaidMeeting N := by
  let w := (Y-1)/2
  have book : 64*Z=81*Y+65 := suffix.book
  have wp : 0<w := by dsimp [w]; omega
  have wo : w%2=1 := by dsimp [w]; omega
  have wl : w<N := by dsimp [w]; omega
  have yp : 0<Y := by omega
  have yo : Y%2=1 := by omega
  obtain ⟨zp,zo⟩ := endpoints yp yo suffix
  have auxBook : 32*Z=81*w+73 := by dsimp [w]; omega
  have aux : Segment w Z 4 5 73 :=
    compile_word [1,1,2,1] wp wo zp zo (by simp [ValWord]) auxBook
  exact ⟨wp,wo,wl,aux,⟨w,Z,_,_,_,4,5,73,wp,wo,wl,zp,zo,compose origin suffix,aux⟩⟩

private def seed (t : Nat) := 787157075983704903+3*2^59*t
private def cut (t : Nat) := 33202580939984334065+2*3^41*t

private theorem cutHistory (t : Nat) :
    Segment (seed t) (cut t) 40 58 46784277401014148057 := by
  obtain ⟨_,_,_,_,_,_,_,s,_,_,hist⟩ := Front4bShortBankU3.historicalU3Renewal t
  have book : 2^58*(3*s+2)=3^40*seed t+46784277401014148057 := hist.book
  have same : 3*s+2=cut t := by
    dsimp [seed,cut] at book ⊢
    omega
  exact cast_segment hist rfl same

/-- The historical change to valuation three grows the rank on an entire physical cylinder. -/
theorem historicalThreeGrowth (u : Nat) :
    let N := seed (1609+2048*u)
    let X := cut (1609+2048*u)
    let Y := 376114786912926976287449+2*3^49*u
    Segment N X 40 58 46784277401014148057 ∧
      Segment N Y 48 69 309255469424634457371769 ∧ heightRank X<heightRank Y := by
  let t := 1609+2048*u
  let Y := 376114786912926976287449+2*3^49*u
  have base : Segment 117403304922675574978919 376114786912926976287449 8 11 7993 :=
    compile_word [1,1,2,1,1,1,1,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have tail : Segment (cut t) Y 8 11 7993 :=
    cast_segment (shifted_segment base 0 41 u)
      (by dsimp [StagedCylinder.offset,cut,t] <;> omega)
      (by dsimp [StagedCylinder.offset,Y] <;> omega)
  refine ⟨cutHistory t,compose (cutHistory t) tail,?_⟩
  unfold heightRank
  dsimp [cut,t,Y]
  omega

/-- An actual changed word enters the half-price window and still pays above N. -/
theorem historicalWeaverCapture (u : Nat) :
    let N := seed (14367305+16777216*u)
    let Y := 26230518785650361324965327+2^7*3^49*u
    let Z := 33198000338088738551909243+2*3^53*u
    let w := (Y-1)/2
    N<Y ∧ Y<2*N+1 ∧ N<Z ∧
      Segment N Y 48 76 309255469424634457371769 ∧
      Segment N Z 52 82 29960954165579822069357129 ∧
      0<w ∧ w%2=1 ∧ w<N ∧ Segment w Z 4 5 73 ∧ PaidMeeting N := by
  let t := 14367305+16777216*u
  let N := seed t
  let Y := 26230518785650361324965327+2^7*3^49*u
  let Z := 33198000338088738551909243+2*3^53*u
  have base : Segment 1048037359631996390667841895 26230518785650361324965327 8 18 7993 :=
    compile_word [1,1,2,1,1,1,1,10] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have fin : Segment 26230518785650361324965327 33198000338088738551909243 4 6 65 :=
    compile_word [1,1,1,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have tail : Segment (cut t) Y 8 18 7993 :=
    cast_segment (shifted_segment base 6 41 u)
      (by dsimp [StagedCylinder.offset,cut,t] <;> omega)
      (by dsimp [StagedCylinder.offset,Y] <;> omega)
  have suffix : Segment Y Z 4 6 65 :=
    cast_segment (shifted_segment fin 0 49 u)
      (by dsimp [StagedCylinder.offset,Y] <;> omega)
      (by dsimp [StagedCylinder.offset,Z] <;> omega)
  have pref : Segment N Y 48 76 309255469424634457371769 := compose (cutHistory t) tail
  have height : Y<2*N+1 := by dsimp [N,seed,t,Y]; omega
  have lo : N<Y := by dsimp [N,seed,t,Y]; omega
  have hi : N<Z := by dsimp [N,seed,t,Z]; omega
  obtain ⟨wp,wo,wl,aux,pay⟩ := threeOnesCapture height pref suffix
  exact ⟨lo,height,hi,pref,compose pref suffix,wp,wo,wl,aux,pay⟩

/-- At the earlier five-ones exit, valuation five followed by three
    gives the quarter-source while keeping the original ledger. -/
theorem fiveThenThreeCapture {N X Y Z j S B : Nat} (height : X+1≤17*N)
    (origin : Segment N X j S B) (five : Segment X Y 10 18 87017)
    (three : Segment Y Z 1 3 1) : PaidMeeting N := by
  have f : 262144*Y=59049*X+87017 := five.book
  have gate : Y<4*N+1 := by omega
  have next := A2Header.physical_endpoint three.physical
  have factor : 3*Y+1=2^3*step Y := by
    change step Y=Z at next
    rw [next]
    exact three.book.symm
  obtain ⟨wp,wo,wl,orig,aux,_⟩ :=
    A2SecondOne.quarter_capture (compose origin five) gate (by decide) factor
  exact ⟨_,step Y,_,_,_,1,1,1,wp,wo,wl,step_pos Y,step_odd Y,orig,aux⟩

end CollatzCharacterBridge.Front4bU3Switch
