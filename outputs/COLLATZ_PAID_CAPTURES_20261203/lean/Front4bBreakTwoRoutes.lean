import Front4bBreakTwo
import A2WeakEight

namespace CollatzCharacterBridge.Front4bBreakTwo

open StagedCylinder (Segment compose)
open A2CertifiedLanding (PaidMeeting)
open Front4bBReentry (lift ShadowBelow)

set_option maxHeartbeats 600000
set_option maxRecDepth 16000

/-- The physical (1,1,2,2,2,2,1) repairs the B residue after a nine
at the paid source. The source's own word is (1,1,9). -/
theorem nineConnector {q : Nat} (guard : q%17179869184=1514375319) :
    ∃ Q D, q<Q ∧ Q%8388608=6544893 ∧ 2048*Q=2187*q+1539 ∧
      Segment (lift q) (lift Q) 7 11 4339 ∧ Segment q D 3 11 19 := by
  let t := q/17179869184
  let Q := 1617157629+18345885696*t
  let D := 19964909+226492416*t
  have qShape : q=1514375319+17179869184*t := by
    have total := Nat.mod_add_div q 17179869184
    rw [guard] at total
    exact total.symm
  have budget : 2048*Q=2187*q+1539 := by
    rw [qShape]
    simp only [Q,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
    simp only [Nat.add_comm (37572373905408*t) 1539,←Nat.add_assoc,Nat.reduceAdd]
  have sourceBook : 2048*D=27*q+19 := by
    rw [qShape]
    simp only [D,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
    simp only [Nat.add_comm (463856467968*t) 19,←Nat.add_assoc,Nat.reduceAdd]
  have originalBook : 2048*lift Q=2187*lift q+4339 := by
    unfold lift
    simp only [Nat.mul_add,Nat.reduceMul]
    rw [Nat.mul_left_comm 2048 3 Q,budget]
    simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul]
  have qp : 0<q := by rw [qShape]; exact Nat.lt_of_lt_of_le (by decide : 0<1514375319) (Nat.le_add_right _ _)
  have qo : q%2=1 := by
    have phase := Nat.mod_mod_of_dvd q (by decide : 2 ∣ 17179869184)
    rw [guard] at phase
    exact phase.symm
  have Qphase : Q%8388608=6544893 := by
    have dvd : 8388608 ∣ 18345885696 := ⟨2187,by decide⟩
    have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd (Nat.dvd_mul_right _ t))
    dsimp only [Q]
    rw [Nat.add_mod,zero]
  have Po : Q%2=1 := by
    have phase := Nat.mod_mod_of_dvd Q (by decide : 2 ∣ 8388608)
    rw [Qphase] at phase
    exact phase.symm
  have dp : 0<D :=
    Nat.lt_of_lt_of_le (by decide : 0<19964909) (Nat.le_add_right _ _)
  have do' : D%2=1 := by
    dsimp only [D]
    simp [Nat.add_mod,Nat.mul_mod]
  have xodd : (lift q)%2=1 := by
    clear qShape budget sourceBook originalBook
    unfold lift
    omega
  have Zodd : (lift Q)%2=1 := by
    clear qShape budget sourceBook originalBook
    unfold lift
    omega
  have growth : q<Q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2048)
    rw [budget]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 2048≤2187))
      (Nat.lt_add_of_pos_right (by decide))
  refine ⟨Q,D,growth,Qphase,budget,?_,?_⟩
  · exact A2SecondSwitchWordCompiler.compile_word [1,1,2,2,2,2,1]
      (by unfold lift; exact Nat.zero_lt_succ _) xodd
      (by unfold lift; exact Nat.zero_lt_succ _) Zodd (by intro a ha; simp at ha; omega) originalBook
  · exact A2SecondSwitchWordCompiler.compile_word [1,1,9] qp qo dp do'
      (by intro a ha; simp at ha; omega) sourceBook

private theorem nineCredit {old q Q : Nat} (large : 128≤old)
    (credit : 16777216*q≤14348907*old+24579393) (book : 2048*Q=2187*q+1539) : Q<old := by
  have eighths : 8*q≤7*old := by clear book; omega
  clear credit
  omega

/-- After charging both parts of the connector, B is physically
readmitted below the rank before the original B credit. -/
theorem nineRestartsB {N old q j S B : Nat} (large : 128≤old) (price : old<N)
    (credit : 16777216*q≤14348907*old+24579393)
    (guard : q%17179869184=1514375319) (origin : Segment N (lift q) j S B) :
    ShadowBelow N old := by
  obtain ⟨Q,_,_,phase,book,pair,_⟩ := nineConnector guard
  have below : Q<old := nineCredit large credit book
  obtain ⟨Z,Y,W,relation,phaseW,aux,first,second⟩ := Front4bBReentry.shadowPhysical phase
  exact ⟨Q,Z,Y,W,_,_,_,below,Nat.lt_trans below price,phaseW,relation,aux,first,second,
    compose (compose (compose origin pair) first) second⟩

private theorem cutPrice {N q v : Nat} (lower : 33≤N) (price : q<N)
    (book : 33554432*v=43046721*q+86321091) : lift v<4*N+1 := by
  have conclusion : 3*v+1<4*N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=33554432)
    have affine : 33554432*(3*v+1)=129140163*q+292517705 := by
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm 33554432 3 v,book,
        ←Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd]
    have rebased : 129140163*(q+1)+163377542=129140163*q+292517705 := by
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.reduceAdd]
    have margin : 129140163*N+163377542<134217728*N := by clear book; omega
    calc
      _ = _ := affine.trans rebased.symm
      _ ≤ 129140163*N+163377542 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt price)) _
      _ < 134217728*N := margin
      _ = _ := by simp only [←Nat.mul_assoc,Nat.reduceMul]
  exact Nat.succ_lt_succ conclusion

private theorem nineOnesEntry {W : Nat} (guard : W%33554432=17273993) :
    lift (87+162*(W/256))=32793599+63700992*(W/33554432) := by
  unfold lift
  have h := Nat.mod_add_div W 33554432
  rw [guard] at h
  have short : W/256=67476+131072*(W/33554432) := by omega
  rw [short]
  omega

private theorem nineEightAffine (k : Nat) :
    6*19683*(32025+62208*k)=256*(14773783+28697814*k)+2 := by
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Nat.add_assoc]
  omega

/-- A new W=137 mod 1024 subfamily that really pays after h=9 ones
and the eight, using the existing A2 source with valuation left free. -/
theorem nineOnesEightW {N q W j S B : Nat} (lower : 33≤N) (price : q<N)
    (guard : W%33554432=17273993) (book : 262144*W=531441*q+939475)
    (origin : Segment N W j S B) : PaidMeeting N := by
  let v := 87+162*(W/256)
  let E := lift v
  let k := W/33554432
  let d := 32025+62208*k
  let Z := 14773783+28697814*k
  have small : W%256=137 := by
    have phase := Nat.mod_mod_of_dvd W (by decide : 256 ∣ 33554432)
    rw [guard] at phase
    exact phase.symm
  obtain ⟨_,vBook,atE⟩ := Front4bBReentry.lowWReentryGrowth small book origin
  have height : E<4*N+1 := cutPrice lower price vBook
  have shape : E=32793599+63700992*k := nineOnesEntry guard
  have fd : 0<d := Nat.lt_of_lt_of_le (by decide : 0<32025) (Nat.le_add_right _ _)
  have base : E+1=2^(7+3)*d := by
    rw [shape]
    change 32793599+63700992*k+1=1024*(32025+62208*k)
    simp only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  have atStart : E=2^(9+1)*d-1 := by rw [←base]; omega
  have run := FixedSourceRun.ones_prefix 9 d fd
  rw [←atStart] at run
  have zodd : Z%2=1 := by dsimp only [Z]; simp [Nat.add_mod,Nat.mul_mod]
  have zp : 0<Z := Nat.lt_of_lt_of_le (by decide : 0<14773783) (Nat.le_add_right _ _)
  have factor : 3*orbit E 9+1=2^8*Z := by
    rw [run.1]
    change 3*(2*19683*d-1)+1=256*Z
    have raw := nineEightAffine k
    change 6*19683*d=256*Z+2 at raw
    have equiv : 6*19683*d=3*(2*19683*d) := by
      simp only [←Nat.mul_assoc,Nat.reduceMul]
    rw [equiv] at raw
    clear book vBook guard shape base run atStart
    omega
  have edge : Segment (orbit E 9) Z 1 8 1 := by
    have eo : orbit E 9%2=1 := by rw [run.1]; omega
    have ep : 0<orbit E 9 := by rw [run.1]; omega
    exact ⟨A2Header.Physical.edge ep eo zp zodd (by decide) factor,factor.symm⟩
  have real : orbit E 10=Z := by
    change step (orbit E 9)=Z
    exact A2Header.physical_endpoint edge.physical
  have split : 3*orbit E (7+2)+1=256*orbit E (7+3) := by
    change 3*orbit E 9+1=256*orbit E 10
    rw [real]
    exact factor
  obtain ⟨_,L,_,wp,wo,wl,_,left,right⟩ := A2WeakEight.history_capture atE height fd base split
  have endpoint := A2Header.physical_endpoint right.physical
  have lp : 0<L := by rw [←endpoint]; exact orbit_pos _ wp _
  have lo : L%2=1 := by rw [←endpoint]; exact orbit_odd _ wo _
  exact ⟨_,L,_,_,_,_,_,_,wp,wo,wl,lp,lo,left,right⟩

/-- The W=649 branch pays or hands A2 a strictly lower pivot.
The physical last valuation is free, and four or more gives descent. -/
theorem w649UnderPivot {N W j S B : Nat} (large : 32≤N) (guard : W%2048=649)
    (floor : N≤(9*W+7)/8) (window : (9*W+7)/8<2*N+1)
    (origin : Segment N W j S B) :
    ∃ a H, 3≤a ∧ H<(9*W+7)/8 ∧ Segment N H (j+7) (S+(8+a))
      (3^7*B+2^S*3997) ∧ (4≤a → A2CertifiedLanding.Descended N) ∧
      (A2FirstCrossingFusion.Paid N ∨ A2BoundedReducer.RemainingBelow N ((9*W+7)/8)) := by
  let t := W/2048
  let V := (9*W+7)/8
  let F := 1853+5832*t
  have wForm : W=649+2048*t := by
    have residues := Nat.mod_add_div W 2048
    rw [guard] at residues
    exact residues.symm
  have vForm : V=731+2304*t := by dsimp [V]; omega
  have wo : W%2=1 := by omega
  have vo : V%2=1 := by rw [vForm]; omega
  have fphase : F%8=5 := by dsimp [F]; omega
  have first : Segment W V 2 3 7 :=
    A2SecondSwitchWordCompiler.compile_word [2,1] (by omega) wo (by omega) vo
      (by intro a ha; simp at ha; omega) (by change 8*V=9*W+7; dsimp [V]; omega)
  have middle : Segment V F 4 5 85 :=
    A2SecondSwitchWordCompiler.compile_word [1,2,1,1] (by omega) vo
      (by dsimp [F]; omega) (by omega) (by intro a ha; simp at ha; omega)
      (by change 32*F=81*V+85; rw [vForm]; dsimp [F]; omega)
  obtain ⟨a,three,lastFactor⟩ := TwosCompression.real_strong_factor F fphase
  let H := step F
  have final := P5R3S5.step_segment F a (by dsimp [F]; omega) (by omega) (by omega) lastFactor
  have tail : Segment V H 5 (5+a) 287 := compose middle final
  have fromW : Segment W H 7 (8+a) 3997 := by
    simpa only [←Nat.add_assoc,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul,Nat.pow_one,Nat.mul_one]
      using compose (compose first middle) final
  have whole := compose origin fromW
  have localBook : 2^(5+a)*H=243*V+287 := tail.book
  have upper : 256*H≤243*V+287 := by
    rw [←localBook]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (show 8≤5+a by omega))
  have strict : H<V := by
    change N≤V at floor
    omega
  have strong (four : 4≤a) : A2CertifiedLanding.Descended N := by
    have bound : 512*H≤243*V+287 := by
      rw [←localBook]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
        (show 9≤5+a by omega))
    change V<2*N+1 at window
    exact ⟨H,_,_,_,step_pos F,step_odd F,by omega,whole⟩
  change V<2*N+1 at window
  have outcome := A2CertifiedLanding.reduce_window_certified (by omega : 1<N)
    whole (step_pos F) (step_odd F) (by omega : H<2*N+1)
  refine ⟨a,H,three,strict,whole,strong,?_⟩
  rcases outcome with down | paid | residual
  · exact Or.inl (Or.inl down)
  · exact Or.inl (Or.inr paid)
  · exact Or.inr (A2BoundedReducer.remaining_strict residual strict)

end CollatzCharacterBridge.Front4bBreakTwo
