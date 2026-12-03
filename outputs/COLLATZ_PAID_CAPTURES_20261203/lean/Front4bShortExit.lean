import Front4bShortBank
import Front4bB8Debt

namespace CollatzCharacterBridge.Front4bShortBank

open StagedCylinder (Segment compose)
open Front4bBReentry (lift)
open A2CertifiedLanding (Descended PaidMeeting)
open A2FirstCrossingFusion (Paid)
open Front4bB8Debt (Admitted)

set_option maxHeartbeats 450000
set_option maxRecDepth 16000

private theorem terminal {X Y r A C : Nat} (positive : 0<X) (odd : X%2=1)
    (tail : Segment X Y r A C) : 0<Y ∧ Y%2=1 := by
  rw [←A2Header.physical_endpoint tail.physical]
  exact ⟨orbit_pos _ positive _,orbit_odd _ odd _⟩

private theorem liftOdd {w : Nat} (odd : w%2=1) : lift w%2=1 := by
  unfold lift
  omega

private theorem shortOdd {D : Nat} (odd : D%2=1) : (9*D+2)%2=1 := by omega

private theorem shadowShift {old Z : Nat} (book : 2048*Z=2187*old+6049) :
    0<Z-2 ∧ 2048*(Z-2)=2187*old+1953 := by omega

/-- Harvest the shifted old shadow before the (1,1,1,4) connector.
The source meets at W, before any residue or parity of the bank is selected. -/
theorem captureBeforeBank {N old Z Y W j S B : Nat}
    (shadow : 2048*Z=2187*old+6049) (zodd : Z%2=1) (align : Y+4=3*Z)
    (price : 2187*old+1953<2048*N)
    (origin : Segment N Y j S B) (tail : Segment Y W 4 7 65) :
    PaidMeeting N := by
  let w := Z-2
  have ⟨wp,wBook⟩ := shadowShift shadow
  change 0<w at wp
  change 2048*w=2187*old+1953 at wBook
  have wo : w%2=1 := by
    clear shadow wBook price origin tail align
    dsimp [w]
    omega
  have paid : w<N := Nat.lt_of_mul_lt_mul_left (a:=2048) (by rw [wBook]; exact price)
  have form : Y=lift w := by
    clear shadow wBook price origin tail paid
    dsimp [w,lift]
    omega
  have yp : 0<Y := by rw [form]; unfold lift; exact Nat.zero_lt_succ _
  have yo : Y%2=1 := by rw [form]; exact liftOdd wo
  obtain ⟨hp,ho⟩ := terminal yp yo tail
  have lower : 128*W=81*Y+65 := tail.book
  have sourceBook : 128*W=243*w+227 := by
    rw [lower,form]
    simp only [lift,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  have src : Segment w W 5 7 227 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,1,2,2] wp wo hp ho
      (by intro a h; simp at h; omega) sourceBook
  exact ⟨w,W,_,_,_,5,7,227,wp,wo,paid,hp,ho,compose origin tail,src⟩

/-- This height band implies the strict price against the original N. -/
theorem earlyPrice {N old : Nat} (large : 25≤N) (ratio : 10*old≤9*N) :
    2187*old+1953<2048*N := by omega

/-- The previous B proof actually constructs the needed two histories.
An entire priced entry class pays before its odd or even reserve is chosen. -/
theorem pricedShadowEntry {N old j S B : Nat} (guard : old%8388608=6544893)
    (price : 2187*old+1953<2048*N) (origin : Segment N (lift old) j S B) :
    PaidMeeting N := by
  obtain ⟨Z,Y,W,align,_,src,first,tail⟩ := Front4bBReentry.shadowPhysical guard
  have oldodd : old%2=1 := by
    have phase := Nat.mod_mod_of_dvd old (by decide : 2 ∣ 8388608)
    rw [guard] at phase
    exact phase.symm
  have zo := orbit_odd old oldodd 7
  rw [A2Header.physical_endpoint src.physical] at zo
  exact captureBeforeBank src.book zo align price (compose origin first) tail

/-- Three backwards ones at the old pivot are already paid in this
class, independently of the price of the shifted old shadow. -/
theorem captureAtOldPivot {N old j S B : Nat} (guard : old%9=8) (oldodd : old%2=1) (price : old<N)
    (origin : Segment N (lift old) j S B) : PaidMeeting N := by
  let w := (8*old-1)/9
  have op := liftOdd oldodd
  have wp : 0<w := by dsimp [w]; omega
  have wo : w%2=1 := by dsimp [w]; omega
  have wl : w<N := by dsimp [w]; omega
  have book : 8*lift old=27*w+19 := by dsimp [lift,w]; omega
  have source : Segment w (lift old) 3 3 19 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,1] wp wo
      (by unfold lift; exact Nat.zero_lt_succ _) op (by intro a h; simp at h; omega) book
  exact ⟨w,lift old,_,_,_,3,3,19,wp,wo,wl,by unfold lift; exact Nat.zero_lt_succ _,op,origin,source⟩

/-- A second cheap old-pivot source, disjoint from the three-ones class. -/
theorem sevenAtOldPivot {N old j S B : Nat} (guard : old%729=68) (oldodd : old%2=1) (price : old<N)
    (origin : Segment N (lift old) j S B) : PaidMeeting N := by
  let t := old/729
  let w := 47+512*t
  have eq : old=68+729*t := by
    have split := Nat.mod_add_div old 729
    rw [guard] at split
    exact split.symm
  have wp : 0<w := Nat.lt_of_lt_of_le (by decide : 0<47) (Nat.le_add_right _ _)
  have wo : w%2=1 := by dsimp [w]; omega
  have small : w<old := by dsimp [w]; omega
  have book : 512*lift old=2187*w+2683 := by
    dsimp [lift,w]
    omega
  have oldp : 0<lift old := by unfold lift; exact Nat.zero_lt_succ _
  have oo := liftOdd oldodd
  have source : Segment w (lift old) 7 9 2683 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,1,2,2,1,1] wp wo oldp oo
      (by intro a ha; simp at ha; omega) book
  exact ⟨w,lift old,_,_,_,7,9,2683,wp,wo,Nat.lt_trans small price,oldp,oo,origin,source⟩

private theorem carryBudget {old q : Nat} (large : 128≤old)
    (credit : 16777216*q≤14348907*old+24579393) : 8*(q+1)≤7*old := by omega

private theorem entryHeight {old q D : Nat} (large : 128≤old)
    (credit : 16777216*q≤14348907*old+24579393) (db : 32*D=27*q+19) :
    256*(9*D+2)≤1701*old := by
  have pack := carryBudget large credit
  clear credit
  omega

private theorem sideSource {D P C : Nat} (book : 128*P=27*(9*D+2)+C) (word : C=37 ∨ C=49) :
    let w := (2*P-1)/3
    3*w+1=2*P ∧ 0<w ∧ w%2=1 ∧ 64*w≤81*D+13 := by
  dsimp only
  omega

private theorem sideRank {old D w : Nat} (pos : 0<old)
    (dbound : 256*D+64≤189*old) (bound : 64*w≤81*D+13) : w<old := by omega

/-- After (2,2,3) or (3,1,3), the smallest one-return inverse with
valuation one is a positive odd source below the unchanged N. -/
theorem shortSideCapture {N old q D j S B P C : Nat}
    (large : 128≤old) (price : old<N)
    (credit : 16777216*q≤14348907*old+24579393)
    (db : 32*D=27*q+19) (dodd : D%2=1)
    (origin : Segment N (9*D+2) j S B)
    (tail : Segment (9*D+2) P 3 7 C) (word : C=37 ∨ C=49) :
    PaidMeeting N := by
  let w := (2*P-1)/3
  have oldBudget := carryBudget large credit
  have dbound : 256*D+64≤189*old := by clear credit; omega
  have endBook : 128*P=27*(9*D+2)+C := tail.book
  obtain ⟨equation,wp,wo,limit⟩ := sideSource endBook word
  have smaller : w<old := sideRank (Nat.lt_of_lt_of_le (by decide : 0<128) large) dbound limit
  obtain ⟨pp,po⟩ := terminal (Nat.zero_lt_succ _) (shortOdd dodd) tail
  have source : Segment w P 1 1 1 :=
    ⟨A2Header.Physical.edge wp wo pp po (by decide) equation,equation.symm⟩
  exact ⟨w,P,_,_,_,_,_,_,wp,wo,Nat.lt_trans smaller price,pp,po,
    compose origin tail,source⟩

/-- Strong exit from the first short block. The old pivot bounds the
returned Front4b frontier; valuation at least five descends outright. -/
theorem strongAfterShort {N old q D j S B a Y : Nat}
    (large : 128≤old) (price : old<N)
    (credit : 16777216*q≤14348907*old+24579393) (db : 32*D=27*q+19) (dodd : D%2=1)
    (origin : Segment N (9*D+2) j S B) (last : Segment (9*D+2) Y 1 a 1) (strength : 3≤a) :
    Front4bB8Weak.Outcome N (lift old) ∧ (5≤a → Descended N) := by
  have width := entryHeight large credit db
  have localBook := last.book
  have upper : 8*Y≤3*(9*D+2)+1 := by
    rw [←localBook]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strength)
  obtain ⟨yp,yo⟩ := terminal (Nat.zero_lt_succ _) (shortOdd dodd) last
  have history := compose origin last
  have small : Y<3*old := by clear credit db; omega
  have minN := Nat.le_trans (by decide : 32≤128) (Nat.le_trans large (Nat.le_of_lt price))
  have widthN := Nat.lt_trans small (Nat.mul_lt_mul_of_pos_left price (by decide : 0<3))
  refine ⟨Front4bB8Weak.consumeUnderThree minN
    (Nat.lt_trans small (Nat.lt_add_of_pos_right (by decide))) widthN yp yo history,?_⟩
  intro strong
  have bound : 32*Y≤3*(9*D+2)+1 := by
    rw [←localBook]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong)
  exact ⟨Y,_,_,_,yp,yo,by clear credit db; omega,history⟩

/-- At the exact debt cut after (2,1), keep the old N and enter
the existing B8 domain if the cut has not yet descended. -/
theorem twoOneToDebt {N old q D j S B M : Nat}
    (large : 128≤old) (price : old<N)
    (credit : 16777216*q≤14348907*old+24579393) (db : 32*D=27*q+19) (dodd : D%2=1)
    (origin : Segment N (9*D+2) j S B) (tail : Segment (9*D+2) M 2 3 7) :
    Descended N ∨ (Admitted N M ∧ Segment N M (j+2) (S+3) (9*B+2^S*7)) := by
  have bound := entryHeight large credit db
  have localBook : 8*M=81*D+25 := by
    have b : 8*M=9*(9*D+2)+7 := tail.book
    clear credit db bound
    omega
  have phase : M%9=2 := by clear credit db; omega
  have above : M<8*N := by clear credit db; omega
  obtain ⟨mp,mo⟩ := terminal (Nat.zero_lt_succ _) (shortOdd dodd) tail
  have history := compose origin tail
  by_cases down : M<N
  · exact Or.inl ⟨M,_,_,_,mp,mo,down,history⟩
  · exact Or.inr ⟨⟨Nat.le_of_not_gt down,above,mo,phase⟩,history⟩

private theorem twosCap {L r : Nat} (word : TwosCompression.Twos L (r+1)) :
    4*orbit L (r+1)≤3*L+1 := by
  induction r with
  | zero => exact Nat.le_of_eq (word 0 (by decide)).symm
  | succ r ih =>
    have base := ih (fun i h => word i (by omega))
    have last := word (r+1) (by omega)
    omega

/-- After the first two, any nonempty block of twos with a strong
release can afford a quarter source. The next valuation is exact. -/
theorem afterTwoBankStrong {N old q D j S B L r a : Nat}
    (large : 128≤old) (price : old<N)
    (credit : 16777216*q≤14348907*old+24579393) (db : 32*D=27*q+19) (dodd : D%2=1)
    (origin : Segment N (9*D+2) j S B) (first : Segment (9*D+2) L 1 2 1)
    (bank : TwosCompression.Twos L (r+1)) (strength : 3≤a)
    (factor : 3*orbit L (r+1)+1=2^a*step (orbit L (r+1))) :
    PaidMeeting N := by
  have budget := entryHeight large credit db
  have firstBook : 4*L=3*(9*D+2)+1 := first.book
  have boundL : L<5*old := by clear credit db; omega
  have boundEnd := twosCap bank
  have height : orbit L (r+1)<4*N+1 := by clear credit db budget firstBook; omega
  obtain ⟨lp,lo⟩ := terminal (Nat.zero_lt_succ _) (shortOdd dodd) first
  have middle := A2LongDosePhysicalWordBridge.twos_segment_of_word lp lo bank
  have prefixTrace := compose (compose origin first) middle
  obtain ⟨wp,wo,wl,h,s,_⟩ := A2SecondOne.quarter_capture prefixTrace height strength factor
  exact ⟨_,_,_,_,_,_,_,_,wp,wo,wl,step_pos _,step_odd _,h,s⟩

/-- On the separate V-entry identified by D, the extra physical two
recovers a strict A2 pivot after (2,1,2,2,2). -/
theorem weakFiveToA2 {N D V j S B : Nat} (seed : 1<N)
    (phase : D%1024=63) (link : 3*V=16*D+1) (window : V<2*N+1)
    (origin : Segment N (9*D+2) j S B) :
    ∃ H, H<V ∧ Segment N H (j+5) (S+9) (243*B+2^S*485) ∧
      (Paid N ∨ A2BoundedReducer.RemainingBelow N V) := by
  let t := D/1024
  let H := 271+4374*t
  have coords : D=63+1024*t := by
    have digits := Nat.mod_add_div D 1024
    rw [phase] at digits
    exact digits.symm
  have ep : 0<9*D+2 := Nat.zero_lt_succ _
  have eo : (9*D+2)%2=1 := by omega
  have hp : 0<H := by dsimp [H]; omega
  have ho : H%2=1 := by dsimp [H]; omega
  have book : 512*H=2187*D+971 := by dsimp [H]; omega
  have word : Segment (9*D+2) H 5 9 485 :=
    A2SecondSwitchWordCompiler.compile_word [2,1,2,2,2] ep eo hp ho
      (by intro a ha; simp at ha; omega) (by change 512*H=243*(9*D+2)+485; omega)
  have smaller : H<V := by omega
  have whole := compose origin word
  refine ⟨H,smaller,whole,?_⟩
  rcases A2CertifiedLanding.reduce_window_certified seed whole hp ho
    (Nat.lt_trans smaller window) with down | paid | residual
  · exact Or.inl (Or.inl down)
  · exact Or.inl (Or.inr paid)
  · exact Or.inr (A2BoundedReducer.remaining_strict residual smaller)

end CollatzCharacterBridge.Front4bShortBank
