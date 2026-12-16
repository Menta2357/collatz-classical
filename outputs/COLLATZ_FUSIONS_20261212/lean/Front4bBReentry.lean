import Front4bB8Weak
import Front4bNR65Transfer
import Front4bQ81
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bBReentry

open StagedCylinder (Segment compose)
open A2CertifiedLanding (Descended PaidMeeting)
open A2FirstCrossingFusion (Paid)
open P5R3S5 (actual_step_factor step_segment)
open FixedSourceRun (Ones)

set_option maxHeartbeats 800000
set_option maxRecDepth 18000

def lift (q : Nat) : Nat := 3*q+2

private theorem edge {x y a : Nat} (xp : 0<x) (xo : x%2=1)
    (yp : 0<y) (yo : y%2=1) (ha : 1≤a) (hf : 3*x+1=2^a*y) :
    Segment x y 1 a 1 :=
  ⟨A2Header.Physical.edge xp xo yp yo ha hf, hf.symm⟩

private theorem lift_odd {q : Nat} (hq : q%2=1) : (lift q)%2=1 := by
  unfold lift
  omega

/-- The quarter source uses the actual valuation of its return. -/
private theorem quarter_histories {N w j S B : Nat}
    (wp : 0<w) (wo : w%2=1) (paid : w<N) (history : Segment N (4*w+1) j S B) :
    PaidMeeting N := by
  obtain ⟨c,hc,factor⟩ := actual_step_factor w wo
  have xfactor : 3*(4*w+1)+1=2^(c+2)*step w := by
    rw [Nat.pow_add]
    change 3*(4*w+1)+1=(2^c*4)*step w
    calc
      _ = 4*(3*w+1) := by omega
      _ = _ := by rw [factor]; ac_rfl
  have tail := edge (by omega : 0<4*w+1) (by omega : (4*w+1)%2=1)
    (step_pos w) (step_odd w) (by omega) xfactor
  exact ⟨w,step w,_,_,_,1,c,1,wp,wo,paid,step_pos _,step_odd _,
    compose history tail,step_segment w c wp wo hc factor⟩

theorem quarterLift {N q j S B : Nat} (hq : q%8=1) (price : 3*q+1<4*N)
    (history : Segment N (lift q) j S B) : PaidMeeting N := by
  let w := (3*q+1)/4
  have eq : lift q=4*w+1 := by dsimp [lift,w]; omega
  rw [eq] at history
  apply quarter_histories (w:=w) _ _ _ history <;> dsimp [w] <;> omega

/-- A guarded pair (2,1) on the original orbit consumes two returns and
retains the same affine representation at its new endpoint. -/
theorem weakPair {q : Nat} (hq : q%16=13) :
    Segment (lift q) (lift ((9*q+3)/8)) 2 3 7 := by
  let u := (9*q+7)/4
  have uodd : u%2=1 := by dsimp [u]; omega
  have qodd : q%2=1 := by omega
  have next := edge (by unfold lift; omega : 0<lift q)
    (lift_odd qodd) (by dsimp [u]; omega : 0<u) uodd (by decide : (1:Nat)≤2)
    (show 3*lift q+1=2^2*u by dsimp [lift,u]; omega)
  have last := edge (by dsimp [u]; omega : 0<u) uodd
    (by unfold lift; omega : 0<lift ((9*q+3)/8))
    (lift_odd (show ((9*q+3)/8)%2=1 by omega)) (by decide : (1:Nat)≤1)
    (show 3*u+1=2^1*lift ((9*q+3)/8) by dsimp [lift,u]; omega)
  exact compose next last

/-- The zero-, one- and two-pair quarter captures all pay against the
old N. The source starts a separate one-return history. -/
theorem captureQuarterClasses {N q j S B : Nat} (qodd : q%2=1)
    (nodd : N%2=1) (price : q<N) (history : Segment N (lift q) j S B)
    (guard : q%8=1 ∨ q%64=29 ∨ q%512=253) : PaidMeeting N := by
  rcases guard with base | first | second
  · exact quarterLift base (by omega) history
  · let u := (9*q+3)/8
    have pair := weakPair (show q%16=13 by omega)
    exact quarterLift (q:=u) (by dsimp [u]; omega) (by dsimp [u]; omega)
      (compose history pair)
  · let u := (9*q+3)/8
    let v := (9*u+3)/8
    have pair := weakPair (show q%16=13 by omega)
    have again := weakPair (q:=u) (show u%16=13 by dsimp [u]; omega)
    exact quarterLift (q:=v) (by dsimp [u,v]; omega) (by dsimp [u,v]; omega)
      (compose (compose history pair) again)

private theorem lift_ones {q r : Nat} (qo : q%2=1) (run : Ones q r) :
    Ones (lift q) r ∧ orbit (lift q) r=lift (orbit q r) := by
  have balanced (i : Nat) (hi : i<r) :
      3*lift (orbit q i)+1=2*lift (orbit q (i+1)) := by
    have real := run i hi
    unfold lift
    omega
  have endpoints (i : Nat) (hi : i≤r) :
      orbit (lift q) i=lift (orbit q i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change step (orbit (lift q) i)=lift (orbit q (i+1))
      rw [ih (by omega)]
      have tail := edge (by unfold lift; omega : 0<lift (orbit q i))
        (lift_odd (orbit_odd q qo i)) (by unfold lift; omega : 0<lift (orbit q (i+1)))
        (lift_odd (orbit_odd q qo (i+1))) (by decide : (1:Nat)≤1) (balanced i (by omega))
      exact A2Header.physical_endpoint tail.physical
  refine ⟨?_,endpoints r (Nat.le_refl _)⟩
  intro i hi
  rw [endpoints i (by omega),endpoints (i+1) (by omega)]
  exact balanced i hi

/-- All lengths of the ones run are allowed. At the source's first two,
the original gains two extra divisions and both trajectories meet. -/
theorem captureAfterSourceOnes {N q r j S B : Nat} (qp : 0<q) (qo : q%2=1)
    (price : q<N) (run : Ones q r) (two : 3*orbit q r+1=4*step (orbit q r))
    (history : Segment N (lift q) j S B) : PaidMeeting N := by
  let F := orbit q r
  let w := step F
  have fp : 0<F := orbit_pos q qp r
  have fo : F%2=1 := orbit_odd q qo r
  have wp : 0<w := step_pos F
  have wo : w%2=1 := step_odd F
  have eq : lift F=4*w+1 := by dsimp only [lift,F,w]; omega
  have ⟨originalRun,last⟩ := lift_ones qo run
  have prefixO := A2HalfAdaptive.ones_segment (lift q) r (by unfold lift; omega)
    (lift_odd qo) originalRun
  rw [last,eq] at prefixO
  have prefixS := A2HalfAdaptive.ones_segment q r qp qo run
  obtain ⟨c,hc,real⟩ := actual_step_factor w wo
  have scaled : 3*(4*w+1)+1=2^(c+2)*step w := by
    rw [Nat.pow_add]
    change 3*(4*w+1)+1=(2^c*4)*step w
    calc
      _ = 4*(3*w+1) := by omega
      _ = _ := by rw [real]; ac_rfl
  have finalO := edge (by omega : 0<4*w+1) (by omega : (4*w+1)%2=1)
    (step_pos w) (step_odd w) (by omega) scaled
  have third := step_segment F 2 fp fo (by decide) (show 3*F+1=2^2*step F from two)
  have finalS := step_segment w c wp wo hc real
  exact ⟨q,step w,_,_,_,_,_,_,qp,qo,price,step_pos _,step_odd _,
    compose (compose history prefixO) finalO,compose (compose prefixS third) finalS⟩

/-- The first break always exists. Its source valuation two pays.
Every other case produces an exact original break of valuation two. -/
theorem captureOrRuptureTwo {N q j S B : Nat} (qp : 0<q) (qo : q%2=1)
    (price : q<N) (history : Segment N (lift q) j S B) :
    PaidMeeting N ∨
      ∃ r b F Y, 3≤b ∧ F=orbit q r ∧ Y=3*2^(b-2)*step F+1 ∧
        Ones q r ∧ Ones (lift q) r ∧
        3*F+1=2^b*step F ∧
        Segment N Y (j+r+1) (S+r+2)
          (3*(3^r*B+2^S*(3^r-2^r))+2^(S+r)) := by
  obtain ⟨r,b,run,hb,breakBook⟩ := A2HalfAdaptive.first_break q qo
  let F := orbit q r
  change 3*F+1=2^b*step F at breakBook
  by_cases two : b=2
  · exact Or.inl (captureAfterSourceOnes qp qo price run (by simpa [two] using breakBook) history)
  · have strong : 3≤b := by omega
    let Y := 3*2^(b-2)*step F+1
    have powEven : 2^(b-2)=2*2^(b-3) := by
      rw [show b-2=b-3+1 by omega,Nat.pow_succ]
      ac_rfl
    have yo : Y%2=1 := by
      dsimp only [Y]
      rw [powEven,show 3*(2*2^(b-3))*step F=2*(3*2^(b-3)*step F) by ac_rfl]
      omega
    have scaled : 2^b*step F=4*(2^(b-2)*step F) := by
      rw [show b=(b-2)+2 by omega,Nat.pow_add]
      change (2^(b-2)*4)*step F=4*(2^(b-2)*step F)
      ac_rfl
    have factor : 3*lift F+1=2^2*Y := by
      rw [scaled] at breakBook
      dsimp only [lift,Y]
      rw [show 3*2^(b-2)*step F=3*(2^(b-2)*step F) by ac_rfl]
      omega
    have part := edge (by unfold lift; omega : 0<lift F) (lift_odd (orbit_odd q qo r))
      (by unfold Y; omega : 0<Y) yo (by decide : (1:Nat)≤2) factor
    have ⟨liftRun,endRun⟩ := lift_ones qo run
    have ones := A2HalfAdaptive.ones_segment (lift q) r (by unfold lift; omega)
      (lift_odd qo) liftRun
    rw [endRun] at ones
    refine Or.inr ⟨r,b,F,Y,strong,rfl,rfl,run,liftRun,breakBook,?_⟩
    simpa only [Nat.pow_one,Nat.mul_one] using compose (compose history ones) part

/-- The repair after one weak pair uses the strict margin of the old
B block. The pair can expand relative to the intermediate cofactor. -/
theorem recoverShadowGuard {N q q' j S B : Nat} (large : 54≤q) (price : q<N)
    (guard : q'%67108864=50556925)
    (margin : 16777216*q'≤14348907*q+24579393)
    (history : Segment N (lift q') j S B) :
    let v := (9*q'+3)/8
    v<q ∧ v<N ∧ v%8388608=6544893 ∧
      Segment N (lift v) (j+2) (S+3) (9*B+2^S*7) := by
  dsimp only
  have pair := weakPair (show q'%16=13 by omega)
  have loss : (9*q'+3)/8<q := by omega
  exact ⟨loss,by omega,by omega,compose history pair⟩

/-- The recovered residue realizes both independent physical books,
including the new W guard. The additive of the original prefix is retained
by composing its incoming Segment with the two original pieces. -/
theorem shadowPhysical {q : Nat} (guard : q%8388608=6544893) :
    ∃ Z Y W, Y+4=3*Z ∧ W%32=25 ∧
      Segment q Z 7 11 6049 ∧ Segment (lift q) Y 7 11 5581 ∧
      Segment Y W 4 7 65 := by
  let t := q/8388608
  let Z := 6989105+8957952*t
  let Y := 20967311+26873856*t
  let W := 13268377+17006112*t
  have split : q=6544893+8388608*t := by dsimp [t]; omega
  have card : Y+4=3*Z := by dsimp [Y,Z]; omega
  have phase : W%32=25 := by dsimp [W]; omega
  have zp : 0<Z := by dsimp [Z]; omega
  have zo : Z%2=1 := by dsimp [Z]; omega
  have yp : 0<Y := by dsimp [Y]; omega
  have yo : Y%2=1 := by dsimp [Y]; omega
  have wp : 0<W := by dsimp [W]; omega
  have wo : W%2=1 := by omega
  have qo : q%2=1 := by omega
  have first : Segment q Z 7 11 6049 :=
    A2SecondSwitchWordCompiler.compile_word [3,1,1,1,1,1,3] (by omega) qo zp zo
      (by intro a ha; simp at ha; omega)
      (by change 2048*Z=2187*q+6049; rw [split]; dsimp [Z]; omega)
  have second : Segment (lift q) Y 7 11 5581 :=
    A2SecondSwitchWordCompiler.compile_word [2,1,2,1,2,2,1] (by unfold lift; omega)
      (lift_odd qo) yp yo (by intro a ha; simp at ha; omega)
      (by change 2048*Y=2187*lift q+5581; rw [split]; dsimp [Y,lift]; omega)
  have third : Segment Y W 4 7 65 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,1,4] yp yo wp wo
      (by intro a ha; simp at ha; omega)
      (by change 128*W=81*Y+65; dsimp [W,Y]; omega)
  exact ⟨Z,Y,W,card,phase,first,second,third⟩

/-- Recover the entire physical B prefix at strictly smaller old rank. -/
theorem recoverShadow {N q q' j S B : Nat} (large : 54≤q) (price : q<N)
    (guard : q'%67108864=50556925)
    (margin : 16777216*q'≤14348907*q+24579393)
    (history : Segment N (lift q') j S B) :
    ∃ v Z Y W, v<q ∧ v<N ∧ W%32=25 ∧ Y+4=3*Z ∧ Segment v Z 7 11 6049 ∧
      Segment (lift v) Y 7 11 5581 ∧ Segment Y W 4 7 65 ∧
      Segment N W ((j+2)+11) ((S+3)+18)
        (3^11*(9*B+2^S*7)+2^(S+3)*585181) := by
  obtain ⟨drop,credit,residue,cut⟩ := recoverShadowGuard large price guard margin history
  obtain ⟨Z,Y,W,relation,phase,shadow,first,second⟩ := shadowPhysical residue
  have tail : Segment (lift ((9*q'+3)/8)) W 11 18 585181 := compose first second
  exact ⟨_,Z,Y,W,drop,credit,phase,relation,shadow,first,second,compose cut tail⟩

/-- B's odd reserve is spent by m twos and one one. The original
ledger supplies the credit bound. No shadow at the new cofactor is assumed. -/
theorem oddReserveReentry {N q V j S B m D : Nat} (count : 1≤m)
    (odd : D%2=1) (shape : V=1+2^(2*m+1)*D)
    (vBook : 2097152*V=4782969*q+10290283)
    (history : Segment N V j S B) :
    let q' := 3^m*D
    q'%2=1 ∧ 16777216*q'≤14348907*q+24579393 ∧
      Segment N (lift q') (j+(m+1)) (S+(2*m+1))
        (3^(m+1)*B+2^S*(3*(4^m-3^m)+2^(2*m))) := by
  dsimp only
  have start : V=TwosCompression.runStart m D :=
    shape.trans (TwosCompression.odd_start m D).symm
  have twos := A2SecondOne.twos_segment m D
  rw [←start] at twos
  have one := A2SecondOne.first_one_segment m D odd
  have endOne : A2SecondOne.afterFirstOne m D=lift (3^m*D) := by
    have book := one.book
    change 2*A2SecondOne.afterFirstOne m D=3*(1+2*3^m*D)+1 at book
    have eq : 2*3^m*D=2*(3^m*D) := by ac_rfl
    rw [eq] at book
    unfold lift
    omega
  rw [endOne] at one
  have localBook : Segment V (lift (3^m*D)) (m+1) (2*m+1)
      (3*(4^m-3^m)+2^(2*m)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose twos one
  have qodd : (3^m*D)%2=1 := by simp [Nat.mul_mod, Nat.pow_mod, odd]
  have powBudget : 8*3^m≤3*2^(2*m+1) := by
    obtain ⟨i,rfl⟩ : ∃ i : Nat, m=i+1 := ⟨m-1,by omega⟩
    rw [show 2*(i+1)+1=2*i+3 by omega,Nat.pow_add 2 (2*i) 3,
      TwosCompression.power_conversion,Nat.pow_succ 3 i]
    change 8*(3^i*3)≤3*(4^i*8)
    calc
      _ = (8*3)*3^i := by ac_rfl
      _ ≤ (8*3)*4^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by ac_rfl
  have localBudget : 8*(3^m*D)+3≤3*V := by
    have bound := Nat.mul_le_mul_right D powBudget
    rw [Nat.mul_assoc,Nat.mul_assoc] at bound
    rw [shape,Nat.mul_add]
    omega
  have scaled := Nat.mul_le_mul_left 2097152 localBudget
  rw [Nat.mul_add,show 2097152*(8*(3^m*D))=16777216*(3^m*D) by
    rw [←Nat.mul_assoc], show (2097152:Nat)*3=6291456 by decide,
    show 2097152*(3*V)=3*(2097152*V) by ac_rfl, vBook] at scaled
  exact ⟨qodd,by omega,compose history localBook⟩

/-- The first two contracted returns land in the A2 window. -/
theorem twoReturnA2 {N q j S B : Nat} (large : 32≤N) (price : q<N)
    (guard : q%16=5) (history : Segment N (lift q) j S B) :
    ∃ Y j' S' B', Y<lift q ∧ Y<2*N+1 ∧ Segment N Y j' S' B' ∧
      A2CertifiedLanding.Landing N Y := by
  let u := (9*q+7)/4
  have uodd : u%4=1 := by dsimp [u]; omega
  have up : 0<u := by dsimp [u]; omega
  have uo : u%2=1 := by omega
  have xo : (lift q)%2=1 := lift_odd (by omega)
  have first := edge (by unfold lift; omega : 0<lift q) xo up uo (by decide : (1:Nat)≤2)
    (show 3*lift q+1=2^2*u by dsimp [lift,u]; omega)
  obtain ⟨a,ha,factor⟩ := actual_step_factor u uo
  have two : 2≤a := by
    by_cases one : a=1
    · rw [one] at factor
      change 3*u+1=2*step u at factor
      have oe := step_odd u
      omega
    · omega
  have upper : 4*step u≤3*u+1 := by
    rw [factor]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) two)
  have ysmall : step u<lift q := by dsimp [lift,u] at upper ⊢; omega
  have ywindow : step u<2*N+1 := by dsimp only [u] at upper ⊢; omega
  have book := compose (compose history first) (step_segment u a up uo ha factor)
  exact ⟨step u,_,_,_,ysmall,ywindow,book,A2CertifiedLanding.reduce_window_certified
    (by omega) book (step_pos _) (step_odd _) ywindow⟩

/-- A strict cofactor drop always yields a physical strict cut in the
existing under-three consumer, with its residual phase made explicit. -/
theorem handoffUnderThree {N q q' j S B : Nat} (large : 32≤N) (odd : q'%2=1)
    (price : q'<N) (drop : q'<q) (history : Segment N (lift q') j S B) :
    Front4bB8Weak.Outcome N (lift q) := by
  exact Front4bB8Weak.consumeUnderThree large (by unfold lift; omega)
    (by unfold lift; omega) (by unfold lift; omega) (lift_odd odd) history

/-- The restricted NR65 corridor is automatically at its low price
when the arrival is an affine reentry below three times N. -/
theorem nr65Reentry {N q j S B : Nat} (large : 4831≤N) (price : q<N)
    (guard : q%2^100=1200938254910416386837907556691)
    (history : Segment N (lift q) j S B) : Descended N := by
  let t := 2+3*(q/2^100)
  have pos : (2:Nat)^100=1267650600228229401496703205376 := by decide
  have qr := Nat.mod_add_div q (2^100)
  have same : lift q=Front4bNR65R1Entry.xAt t := by
    dsimp [lift,Front4bNR65R1Entry.xAt,t]
    rw [pos] at qr guard
    try rw [pos]
    omega
  rw [same] at history
  exact Front4bNR65Transfer.r1LowClose large
    (by rw [←same]; unfold lift; omega) history

/-- The old cofactor is a paid source for Q81 in this congruence.
The original starts from its already certified physical reentry. -/
theorem q81Reentry {N q j S B : Nat} (price : q<N) (guard : q%32768=26901)
    (history : Segment N (lift q) j S B) : PaidMeeting N := by
  let a := (3*q+1)/64
  have ap : 0<a := by dsimp [a]; omega
  have ao : a%2=1 := by dsimp [a]; omega
  have eq : lift q=64*a+1 := by dsimp [a,lift]; omega
  have align : (27*a+1)%512=256 := by dsimp [a]; omega
  have source := edge (by omega : 0<q) (by omega : q%2=1) ap ao
    (by decide : (1:Nat)≤6) (by dsimp [a]; change 3*q+1=64*((3*q+1)/64); omega)
  have first := edge (by unfold lift; omega : 0<lift q) (lift_odd (by omega : q%2=1))
    (by omega : 0<48*a+1) (by omega : (48*a+1)%2=1) (by decide : (1:Nat)≤2)
    (by rw [eq]; change 3*(64*a+1)+1=4*(48*a+1); omega)
  obtain ⟨_,z,_,zp,zo,qp,qo,ql,orig,aux⟩ := Front4bQ81.reverseCaptureC6
    (compose history first) source (by omega) (by omega) price ap ao rfl align
  exact ⟨q,z,_,_,_,_,_,_,qp,qo,ql,zp,zo,orig,aux⟩

end CollatzCharacterBridge.Front4bBReentry
