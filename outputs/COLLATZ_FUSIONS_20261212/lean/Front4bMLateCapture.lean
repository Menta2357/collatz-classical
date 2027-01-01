import Front4bShortConnectorsFusion

namespace CollatzCharacterBridge.Front4bMLateCapture

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word cost total)
open A2CertifiedLanding (PaidMeeting)

set_option maxHeartbeats 950000
set_option maxRecDepth 16000

/-- Accumulate the additive of q copies of a block of clock (14,22). -/
def bankSum : Nat → Nat
  | 0 => 0
  | q+1 => 4782969*bankSum q+4194304^q

private theorem bankSumIdentity (q : Nat) :
    588665*bankSum q+4194304^q=4782969^q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [bankSum,Nat.pow_succ,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega

private theorem binaryBank (q : Nat) : 2^(22*q)=4194304^q := by rw [Nat.pow_mul]

private theorem ternaryBank (q : Nat) : 3^(14*q)=4782969^q := by rw [Nat.pow_mul]

private theorem wordTotalAppend (x y : List Nat) : total (x++y)=total x+total y := by
  induction x with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,Nat.add_assoc]

private theorem wordCostAppend (x y : List Nat) :
    cost (x++y)=3^y.length*cost x+2^total x*cost y := by
  induction x with
  | nil => simp [cost,total]
  | cons a xs ih =>
    simp only [List.cons_append,List.length_append,cost,total,ih,Nat.pow_add,Nat.mul_add]
    ac_rfl

private def companion : List Nat := [1,1,1,1,1,1,1,2,1,1,3,6,1,1]

private def copies : Nat → List Nat
  | 0 => []
  | q+1 => copies q++companion

private theorem copiesLength (q : Nat) : (copies q).length=14*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [copies,List.length_append,ih,show companion.length=14 by decide]
    omega

private theorem copiesTotal (q : Nat) : total (copies q)=22*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [copies,wordTotalAppend,ih,show total companion=22 by decide]
    omega

private theorem copiesCost (q : Nat) : cost (copies q)=10249337*bankSum q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [copies,wordCostAppend,ih,bankSum,copiesTotal,binaryBank,show companion.length=14 by decide,
      show cost companion=10249337 by decide,Nat.mul_add,←Nat.mul_assoc,Nat.reducePow,Nat.reduceMul]
    omega

private theorem copiesValid (q : Nat) : ValWord (copies q) := by
  intro a member
  induction q with
  | zero => simp [copies] at member
  | succ q ih =>
    rcases List.mem_append.mp member with mem | mem
    · exact ih mem
    · simp [companion] at mem
      omega

/-- Same clock, different additive. The whole companion word is physical
and its initial source is strictly below the original N. -/
theorem pricedTransport {N W X q : Nat} (large : 32≤N) (low : 14*N<W) (high : W<15*N)
    (phaseW : W%32=11) (phaseX : X%32=11)
    (bank : Segment W X (14*q) (22*q) (16234477*bankSum q)) :
    ∃ w H, 0<w ∧ w%2=1 ∧ w<N ∧ W=16*w+251 ∧ 0<H ∧ H%2=1 ∧ X=16*H+251 ∧
      Segment w H (14*q) (22*q) (10249337*bankSum q) := by
  let w := (W-251)/16
  let H := (X-251)/16
  have book : 4194304^q*X=4782969^q*W+16234477*bankSum q := by
    simpa only [binaryBank,ternaryBank] using bank.book
  have invariant := bankSumIdentity q
  have compare : W≤X := by
    by_cases h : W≤X
    · exact h
    have left := Nat.mul_lt_mul_of_pos_left (by omega : X<W)
      (Nat.pow_pos (by decide : 0<(4194304:Nat)) (n := q))
    have right := Nat.mul_le_mul_right W (by omega : 4194304^q≤4782969^q)
    omega
  have ww : W=16*w+251 := by dsimp only [w]; omega
  have xh : X=16*H+251 := by dsimp only [H]; omega
  have wPos : 0<w := by omega
  have hPos : 0<H := by omega
  have wOdd : w%2=1 := by omega
  have hOdd : H%2=1 := by omega
  have rearranged : 16*(4194304^q*H)+251*4194304^q=
      16*(4782969^q*w)+251*4782969^q+16234477*bankSum q := by
    calc
      _ = 4194304^q*(16*H+251) := by rw [Nat.mul_add]; ac_rfl
      _ = 4782969^q*(16*w+251)+16234477*bankSum q := by simpa only [←ww,←xh] using book
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  have scale := congrArg (fun x : Nat => 251*x) invariant
  change 251*(588665*bankSum q+4194304^q)=251*4782969^q at scale
  rw [Nat.mul_add,←Nat.mul_assoc] at scale
  have aux : 4194304^q*H=4782969^q*w+10249337*bankSum q := by omega
  have physical : Segment w H (14*q) (22*q) (10249337*bankSum q) := by
    simpa only [copiesLength,copiesTotal,copiesCost] using
      compile_word (copies q) wPos wOdd hPos hOdd (copiesValid q) (by
        simpa only [copiesLength,copiesTotal,copiesCost,binaryBank,ternaryBank] using aux)
  exact ⟨w,H,wPos,wOdd,by omega,ww,hPos,hOdd,xh,physical⟩

/-- The original completes its first thirteen valuations and then takes
three. Its companion instead takes four at the twelfth return. -/
theorem ruptureBridge {X R H : Nat} (hp : 0<H) (ho : H%2=1)
    (relation : X=16*H+251) (rupture : Segment X R 14 23 16234477) :
    ∃ J, 0<J ∧ J%2=1 ∧ 2*R=9*J+271 ∧ Segment H J 12 18 556273 := by
  have book : 8388608*R=4782969*X+16234477 := rupture.book
  have phase : R%9=5 := by omega
  let J := (2*R-271)/9
  have shifted : 2*R=9*J+271 := by dsimp only [J]; omega
  have jp : 0<J := by omega
  have jo : J%2=1 := by omega
  have right : 8388608*R=76527504*H+1216759696 := by
    simpa only [relation,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd,Nat.add_assoc]
      using book
  have left : 8388608*R=37748736*J+1136656384 := by
    have scaled := congrArg (fun x : Nat => 4194304*x) shifted
    change 4194304*(2*R)=4194304*(9*J+271) at scaled
    simpa only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul] using scaled
  have numeric : 37748736*J=76527504*H+80103312 :=
    Nat.add_right_cancel (show 37748736*J+1136656384=(76527504*H+80103312)+1136656384 by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using left.symm.trans right)
  have source : 2^18*J=3^12*H+556273 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(144:Nat))
    simpa only [Nat.mul_add,←Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using numeric
  let word := [1,1,1,1,1,1,1,2,1,1,3,4]
  have len : word.length=12 := by decide
  have sum : total word=18 := by decide
  have add : cost word=556273 := by decide
  have physical : Segment H J 12 18 556273 := by
    simpa only [len,sum,add] using compile_word word hp ho jp jo (by simp [word,ValWord])
      (by simpa only [len,sum,add] using source)
  exact ⟨J,jp,jo,shifted,physical⟩

/-- The original (4,a) and auxiliary (1,6,4,a-6) now meet. -/
theorem lateSuffix {R J Q a : Nat} (strong : 7≤a) (jp : 0<J) (jo : J%2=1)
    (relation : 2*R=9*J+271) (tail : Segment R Q 2 (4+a) 19) :
    Segment J Q 4 (5+a) 2477 := by
  have book : 2^(4+a)*Q=9*R+19 := tail.book
  have twice : 2*(2^(4+a)*Q)=81*J+2477 := by omega
  have source : 2^(5+a)*Q=81*J+2477 := by
    rw [show 5+a=1+(4+a) by omega,Nat.pow_add,Nat.mul_assoc]
    exact twice
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical,show (2:Nat)=1+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  let word := [1,6,4,a-6]
  have clock : total word=5+a := by simp [word,total]; omega
  have additive : cost word=2477 := by simp [word,cost]
  have len : word.length=4 := rfl
  have valid : ValWord word := by
    intro x member
    simp only [word,List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  simpa only [len,clock,additive] using
    compile_word word jp jo bits.1 bits.2 valid (by simpa only [len,clock,additive] using source)

/-- The two books share an actual terminal and only the auxiliary source
is charged against the original N. -/
theorem capture {N W X R Q j S B q a : Nat} (large : 32≤N)
    (low : 14*N<W) (high : W<15*N) (phaseW : W%32=11)
    (history : Segment N W j S B)
    (bank : Segment W X (14*q) (22*q) (16234477*bankSum q))
    (rupture : Segment X R 14 23 16234477) (tail : Segment R Q 2 (4+a) 19)
    (strong : 7≤a) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<N ∧ W=16*w+251 ∧
      Segment N Q (j+(14*q+16)) (S+(22*q+(27+a)))
        (3^(14*q+16)*B+2^S*(3^16*(16234477*bankSum q)+2^(22*q)*305493845)) ∧
      Segment w Q (14*q+16) (22*q+(23+a))
        (3^16*(10249337*bankSum q)+2^(22*q)*694388801) ∧ PaidMeeting N := by
  have book : 8388608*R=4782969*X+16234477 := rupture.book
  have phaseX : X%32=11 := by omega
  obtain ⟨w,H,wp,wo,price,ww,hp,ho,xh,auxBank⟩ :=
    pricedTransport large low high phaseW phaseX bank
  obtain ⟨J,jp,jo,rel,auxRupture⟩ := ruptureBridge hp ho xh rupture
  have sourceTail := lateSuffix strong jp jo rel tail
  have originalTail : Segment X Q 16 (27+a) 305493845 := by
    simpa only [←Nat.add_assoc,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] using compose rupture tail
  have auxiliaryTail : Segment H Q 16 (23+a) 694388801 := by
    simpa only [←Nat.add_assoc,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
      using compose auxRupture sourceTail
  have original := compose history (compose bank originalTail)
  have auxiliary := compose auxBank auxiliaryTail
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical,show (2:Nat)=1+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  exact ⟨w,wp,wo,price,ww,original,auxiliary,
    ⟨w,Q,_,_,_,_,_,_,wp,wo,price,bits.1,bits.2,original,auxiliary⟩⟩

end CollatzCharacterBridge.Front4bMLateCapture
