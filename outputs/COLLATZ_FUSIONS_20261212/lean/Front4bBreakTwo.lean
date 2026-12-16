import Front4bBClosure

namespace CollatzCharacterBridge.Front4bBreakTwo

open StagedCylinder (Segment compose)
open A2CertifiedLanding (PaidMeeting)
open A2FirstCrossingFusion (Paid)
open Front4bBReentry (lift ShadowBelow)
open FixedSourceRun (Ones)
open P5R3S5 (actual_step_factor step_segment)

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

/-- The original smaller source reaches D with the exact two clocks. -/
theorem sourceHistory {q h b D : Nat} (qp : 0<q) (qo : q%2=1) (run : Ones q h)
    (bp : 1≤b) (exit : 3*orbit q h+1=2^b*step (orbit q h)) (endAt : D=step (orbit q h)) :
    Segment q D (h+1) (h+b) (3*(3^h-2^h)+2^h) := by
  subst D
  have ones := A2HalfAdaptive.ones_segment q h qp qo run
  have next := step_segment (orbit q h) b (orbit_pos q qp h) (orbit_odd q qo h) bp exit
  simpa only [Nat.pow_one,Nat.mul_one] using compose ones next

/-- Both parities of the bank use the same exact price in the source
coordinates. The term on the left charges the additive. -/
theorem cofactorBalance {q h b r D : Nat} (run : Ones q h)
    (factor : 3*orbit q h+1=2^b*D) :
    2^(h+b)*(3^(r+1)*D)+2^(h+1)*3^(r+1)=3^(h+r+2)*(q+1) := by
  have sync := FixedSourceRun.ones_balanced q h run
  have plus : 2^(h+b)*D+2^(h+1)=3^(h+1)*(q+1) := calc
    _ = 2^h*(2^b*D+2) := by
      rw [Nat.pow_add 2 h b,Nat.pow_succ 2 h,Nat.mul_add,Nat.mul_assoc]
    _ = 3*(2^h*(orbit q h+1)) := by
      rw [←factor]
      have sum : 3*orbit q h+1+2=3*(orbit q h+1) := by omega
      rw [sum]
      ac_rfl
    _ = _ := by rw [sync,Nat.pow_succ 3 h]; ac_rfl
  calc
    _ = 3^(r+1)*(2^(h+b)*D+2^(h+1)) := by rw [Nat.mul_add]; ac_rfl
    _ = _ := by
      rw [plus,show h+r+2=(r+1)+(h+1) by omega,Nat.pow_add 3 (r+1) (h+1),Nat.mul_assoc]

/-- A nonpositive multiplicative gain after the entire bank implies
the new cofactor is at most the old one, including the additive. -/
theorem cofactorAtMost {q h b r D : Nat} (run : Ones q h)
    (factor : 3*orbit q h+1=2^b*D) (budget : 3^(h+r+2)≤2^(h+b)) :
    3^(r+1)*D≤q := by
  have ledger := cofactorBalance (r:=r) run factor
  have pos : 0<2^(h+1)*3^(r+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have small : 2^(h+b)*(3^(r+1)*D)<2^(h+b)*(q+1) := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right (q+1) budget)
    rw [←ledger]
    exact Nat.lt_add_of_pos_right pos
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left small)

/-- The odd bank consists of r exact twos, then one. Its ending
checkpoint has the same affine lift form. -/
theorem oddBank {N Y j S B r D : Nat} (odd : D%2=1)
    (shape : Y=1+3*2^(2*r+1)*D) (history : Segment N Y j S B) :
    Segment N (lift (3^(r+1)*D)) (j+(r+1)) (S+(2*r+1))
      (3^(r+1)*B+2^S*(3*(4^r-3^r)+2^(2*r))) := by
  let A := 3*D
  have ao : A%2=1 := by dsimp [A]; omega
  have first : Y=TwosCompression.runStart r A := by
    rw [shape,TwosCompression.odd_start]
    dsimp [A]
    ac_rfl
  have twos := A2SecondOne.twos_segment r A
  rw [←first] at twos
  have one := A2SecondOne.first_one_segment r A ao
  have last : A2SecondOne.afterFirstOne r A=lift (3^(r+1)*D) := by
    have book := one.book
    change 2*A2SecondOne.afterFirstOne r A=3*(1+2*3^r*A)+1 at book
    have scale : 2*3^r*A=2*(3^(r+1)*D) := by dsimp [A]; rw [Nat.pow_succ]; ac_rfl
    rw [scale] at book
    unfold lift
    omega
  rw [last] at one
  have tail : Segment Y (lift (3^(r+1)*D)) (r+1) (2*r+1)
      (3*(4^r-3^r)+2^(2*r)) :=
    by simpa only [Nat.pow_one,Nat.mul_one] using compose twos one
  exact compose history tail

/-- The even bank reaches 4*w+1; the true next valuation remains free. -/
theorem evenBankCapture {N Y j S B r D : Nat} (odd : D%2=1)
    (shape : Y=1+3*2^(2*r+2)*D) (history : Segment N Y j S B)
    (price : 3^(r+1)*D<N) : PaidMeeting N := by
  let A := 3*D
  let w := 3^(r+1)*D
  have first : Y=TwosCompression.runStart r (2*A) := by
    rw [shape,TwosCompression.even_start]
    dsimp [A]
    ac_rfl
  have endForm : TwosCompression.runEnd r (2*A)=4*w+1 := by
    unfold TwosCompression.runEnd
    dsimp [A,w]
    rw [Nat.pow_succ]
    change 1+2*3^r*(2*(3*D))=(2*2)*(3^r*3*D)+1
    ac_rfl
  have twos := A2SecondOne.twos_segment r (2*A)
  rw [←first,endForm] at twos
  have fromN := compose history twos
  obtain ⟨b,three,exactFactor⟩ := TwosCompression.real_strong_factor (4*w+1)
    (by
      have wo : w%2=1 := by dsimp [w]; simp [Nat.mul_mod,Nat.pow_mod,odd]
      omega)
  obtain ⟨wp,wo,wl,original,source,_⟩ :=
    A2SecondOne.quarter_capture fromN (by omega) three exactFactor
  exact ⟨_,_,_,_,_,_,_,_,wp,wo,wl,step_pos _,step_odd _,original,source⟩

/-- One complete guarded two-bank disjunction. Its odd outcome has a
strictly smaller cofactor than the pivot preceding the original B credit. -/
theorem budgetedTwoBreak {N old q h b D Y j S B : Nat}
    (prior : q<old) (price : q<N) (odd : D%2=1) (run : Ones q h)
    (bmin : 3≤b) (factor : 3*orbit q h+1=2^b*D)
    (shape : Y=1+3*2^(b-2)*D) (history : Segment N Y j S B)
    (budget : 3^(h+(b-3)/2+2)≤2^(h+b)) :
    PaidMeeting N ∨ ∃ v J S' C, v≤q ∧ v<old ∧ v<N ∧ v%2=1 ∧
      Segment N (lift v) J S' C := by
  let r := (b-3)/2
  have amount := cofactorAtMost (r:=r) run factor budget
  have split : b=2*r+3 ∨ b=2*r+4 := by dsimp [r]; omega
  rcases split with mode | mode
  · have edge := oddBank (r:=r) odd (by simpa [show b-2=2*r+1 by omega] using shape) history
    refine Or.inr ⟨_,_,_,_,amount,by omega,by omega,?_,edge⟩
    simp [Nat.mul_mod,Nat.pow_mod,odd]
  · exact Or.inl (evenBankCapture (r:=r) odd
      (by simpa [show b-2=2*r+2 by omega] using shape) history (by omega))

private theorem carriedCredit {old q h b r D : Nat} (large : 128≤old)
    (credit : 16777216*q≤14348907*old+24579393) (run : Ones q h)
    (factor : 3*orbit q h+1=2^b*D) (gain : 7*3^(h+r+2)≤8*2^(h+b)) :
    3^(r+1)*D<old := by
  have first : 8*(q+1)≤7*old := by clear gain factor; omega
  have budget : 3^(h+r+2)*(q+1)≤2^(h+b)*old := by
    apply Nat.le_of_mul_le_mul_left (c:=8)
    · exact calc
        _ = 3^(h+r+2)*(8*(q+1)) := by ac_rfl
        _ ≤ 3^(h+r+2)*(7*old) := Nat.mul_le_mul_left _ first
        _ = (7*3^(h+r+2))*old := by ac_rfl
        _ ≤ (8*2^(h+b))*old := Nat.mul_le_mul_right _ gain
        _ = _ := by ac_rfl
    · decide
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(h+b))
  apply Nat.lt_of_lt_of_le _ budget
  rw [←cofactorBalance (r:=r) run factor]
  exact Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The complete connector can expand against the intermediate q.
The credit from the original B block still pays at the old pivot. -/
theorem carriedBudgetTwoBreak {N old q h b D Y j S B : Nat}
    (large : 128≤old) (price : old<N)
    (credit : 16777216*q≤14348907*old+24579393)
    (odd : D%2=1) (run : Ones q h) (bmin : 3≤b) (factor : 3*orbit q h+1=2^b*D)
    (shape : Y=1+3*2^(b-2)*D) (history : Segment N Y j S B)
    (gain : 7*3^(h+(b-3)/2+2)≤8*2^(h+b)) :
    PaidMeeting N ∨ ∃ v J S' C, v<old ∧ v<N ∧ v%2=1 ∧ Segment N (lift v) J S' C := by
  let r := (b-3)/2
  have bound := carriedCredit (r:=r) large credit run factor gain
  have split : b=2*r+3 ∨ b=2*r+4 := by dsimp [r]; omega
  rcases split with mode | mode
  · have next := oddBank (r:=r) odd (by simpa [show b-2=2*r+1 by omega] using shape) history
    refine Or.inr ⟨_,_,_,_,bound,Nat.lt_trans bound price,?_,next⟩
    simp [Nat.mul_mod,Nat.pow_mod,odd]
  · exact Or.inl (evenBankCapture (r:=r) odd
      (by simpa [show b-2=2*r+2 by omega] using shape) history (Nat.lt_trans bound price))

/-- In the b=4 bank with a physical six, replace the intermediate
source 3*D by the original paid source q, with two more source returns. -/
theorem evenFourSixCapture {N q h D Y L j S B : Nat}
    (qp : 0<q) (qo : q%2=1) (price : q<N) (run : Ones q h)
    (factor : 3*orbit q h+1=2^4*step (orbit q h)) (endAt : D=step (orbit q h))
    (yShape : Y=12*D+1) (origin : Segment N Y j S B) (six : Segment Y L 1 6 1) :
    PaidMeeting N := by
  have prefixS := sourceHistory qp qo run (by decide : 1≤(4:Nat)) factor endAt
  have dp : 0<D := by rw [endAt]; exact step_pos _
  have do' : D%2=1 := by rw [endAt]; exact step_odd _
  have lp : 0<L := by rw [←A2Header.physical_endpoint six.physical]; exact step_pos _
  have lo : L%2=1 := by rw [←A2Header.physical_endpoint six.physical]; exact step_odd _
  have twoBook : 4*(4*L+1)=9*D+5 := by
    have equation : 64*L=3*Y+1 := six.book
    rw [yShape] at equation
    omega
  have two : Segment D (4*L+1) 2 2 5 :=
    A2SecondSwitchWordCompiler.compile_word [1,1] dp do' (by omega) (by omega)
      (by intro a ha; simp at ha; omega) twoBook
  obtain ⟨c,hc,real⟩ := actual_step_factor L lo
  have sFactor : 3*(4*L+1)+1=2^(c+2)*step L := by
    rw [Nat.pow_add]
    change 3*(4*L+1)+1=(2^c*4)*step L
    calc
      _ = 4*(3*L+1) := by omega
      _ = _ := by rw [real]; ac_rfl
  have lastS : Segment (4*L+1) (step L) 1 (c+2) 1 :=
    ⟨A2Header.Physical.edge (by omega) (by omega) (step_pos _) (step_odd _) (by omega) sFactor,
      sFactor.symm⟩
  exact ⟨q,step L,_,_,_,_,_,_,qp,qo,price,step_pos _,step_odd _,
    compose (compose origin six) (step_segment L c lp lo hc real),compose (compose prefixS two) lastS⟩

end CollatzCharacterBridge.Front4bBreakTwo
