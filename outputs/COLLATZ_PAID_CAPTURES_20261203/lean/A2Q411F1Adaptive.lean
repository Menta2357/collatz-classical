import A2H18Q411T96
import A2H18WeakT94

namespace CollatzCharacterBridge.A2Q411F1Adaptive

open A2MixedWordSeparation (Run run_segment)
open A2SecondSwitchWordCompiler (total cost ValWord compile_word)
open FixedSourceRun (Ones ones_prefix)
open StagedCylinder (Segment compose)

private theorem main_shape {Z m d : Nat} (split : Z+1=18*(2^m*d)) :
    Z=2^(m+1)*(9*d)-1 := by
  rw [Nat.pow_succ]
  have h : 2^m*2*(9*d)=18*(2^m*d) := by
    change 2^m*2*(9*d)=(2*9)*(2^m*d)
    ac_rfl
  omega

/-- The source stays below the original N, while its opening ones
    are physically synchronized with any finite run of ones from Z. -/
theorem scaled_ones_capture {N Z j s B m d b : Nat}
    (origin : Segment N Z j s B) (dp : 0<d)
    (split : Z+1=18*(2^m*d)) (budget : 2*(Z+1)≤9*N) (strong : 3≤b)
    (factor : 3*orbit Z m+1=2^b*orbit Z (m+1)) :
    A2CertifiedLanding.PaidMeeting N := by
  let w := 2^(m+1)*(2*d)-1
  let U := orbit Z m
  let P := orbit w m
  let R := orbit Z (m+1)
  have wn : 2^(m+1)*(2*d)=4*(2^m*d) := by
    rw [Nat.pow_succ]
    change 2^m*2*(2*d)=(2*2)*(2^m*d)
    ac_rfl
  have base : 0<2^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
  have wp : 0<w := by dsimp [w]; rw [wn]; omega
  have wo : w%2=1 := by dsimp [w]; rw [wn]; omega
  have small : w<N := by dsimp [w]; rw [wn]; omega
  have zp : 0<Z := by omega
  have zo : Z%2=1 := by omega
  have shape := main_shape split
  have originalOnes : Ones Z m := by rw [shape]; exact (ones_prefix m (9*d) (by omega)).2
  have endOriginal : U=2*3^m*(9*d)-1 := by
    dsimp only [U]
    rw [shape]
    exact (ones_prefix m (9*d) (by omega)).1
  have ⟨endSource,sourceOnes⟩ := ones_prefix m (2*d) (by omega)
  change P=2*3^m*(2*d)-1 at endSource
  have aligned : 9*(P+1)=2*(U+1) := by
    rw [endSource,endOriginal]
    have h : 0<3^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
    have eqP : 2*3^m*(2*d)=4*(3^m*d) := by
      change 2*3^m*(2*d)=(2*2)*(3^m*d); ac_rfl
    have eqU : 2*3^m*(9*d)=18*(3^m*d) := by
      change 2*3^m*(9*d)=(2*9)*(3^m*d); ac_rfl
    rw [eqP,eqU]
    omega
  have rp : 0<R := orbit_pos Z zp _
  have ro : R%2=1 := orbit_odd Z zo _
  have pp : 0<P := orbit_pos w wp _
  have po : P%2=1 := orbit_odd w wo _
  have originalTail : Segment U R 1 b 1 :=
    ⟨A2Header.Physical.edge (orbit_pos Z zp m) (orbit_odd Z zo m) rp ro (by omega) factor,
      factor.symm⟩
  let word := [1,2,b-2]
  have len : word.length=3 := rfl
  have add : cost word=23 := rfl
  have vals : total word=b+1 := by simp only [word,total]; omega
  have valid : ValWord word := by
    intro a h
    simp only [word,List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have book : 2^total word*R=3^word.length*P+cost word := by
    rw [len,add,vals,Nat.pow_succ,Nat.mul_comm (2^b) 2,Nat.mul_assoc]
    have edge : 3*U+1=2^b*R := factor
    rw [←edge]
    simp only [Nat.reducePow]
    omega
  have sourceTail := compile_word word pp po rp ro valid book
  have pre := A2HalfAdaptive.ones_segment Z m zp zo originalOnes
  have sourcePre := A2HalfAdaptive.ones_segment w m wp wo sourceOnes
  exact ⟨w,R,_,_,_,_,_,_,wp,wo,small,rp,ro,
    compose (compose origin pre) originalTail,compose sourcePre sourceTail⟩

private theorem first_rupture_or_paid {N Z j s B : Nat}
    (origin : Segment N Z j s B) (positive : 0<(Z+1)/18)
    (divisible : 18∣Z+1) (budget : 2*(Z+1)≤9*N) :
    ∃ m b, Ones Z m ∧ 2≤b ∧ 3*orbit Z m+1=2^b*orbit Z (m+1) ∧
      (b=2 ∨ A2CertifiedLanding.PaidMeeting N) := by
  let v := (Z+1)/18
  have vp : 0<v := positive
  obtain ⟨m,vm⟩ := oddPart_factor v vp
  let d := oddPart v
  have dp : 0<d := oddPart_pos_and_odd v vp |>.1
  have oddd : d%2=1 := oddPart_pos_and_odd v vp |>.2
  have base : Z+1=18*v := by dsimp [v]; exact (Nat.mul_div_cancel' divisible).symm
  have balance : Z+1=18*(2^m*d) := by change v=2^m*d at vm; rw [base,vm]
  have zo : Z%2=1 := by omega
  have shape := main_shape balance
  have ones : Ones Z m := by rw [shape]; exact (ones_prefix m (9*d) (by omega)).2
  have endOfOnes : orbit Z m=2*3^m*(9*d)-1 := by
    rw [shape]
    exact (ones_prefix m (9*d) (by omega)).1
  have ternaryOdd : (3:Nat)^m%2=1 := by simp [Nat.pow_mod]
  have productOdd : (3^m*d)%2=1 := by rw [Nat.mul_mod,ternaryOdd,oddd]
  have align : 2*3^m*(9*d)=18*(3^m*d) := by
    change 2*3^m*(9*d)=(2*9)*(3^m*d); ac_rfl
  have phase : orbit Z m%4=1 := by
    rw [endOfOnes,align]
    have h : 0<3^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
    omega
  obtain ⟨b,bpos,bfactor⟩ := P5R3S5.actual_step_factor (orbit Z m) (orbit_odd Z zo m)
  change 3*orbit Z m+1=2^b*orbit Z (m+1) at bfactor
  have two : 2≤b := by
    by_cases one : b=1
    · rw [one,Nat.pow_one] at bfactor
      have odd := orbit_odd Z zo (m+1)
      omega
    · omega
  refine ⟨m,b,ones,two,bfactor,?_⟩
  by_cases cut : b=2
  · exact Or.inl cut
  · exact Or.inr (scaled_ones_capture origin dp balance budget (by omega) bfactor)

/-- The literal Q phase gives a real valuation-one arista at T95.
    Its next maximal run pays through every rupture other than 2. -/
theorem q411_f1_adaptive {word : List Bool} {N V Q0 z Q j s B : Nat}
    (large : 1020≤N) (oddV : V%2=1) (quota : 100*V≤189*N)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18)
    (six : Segment z Q 1 6 1) (phase : Q%2048=411) :
    ∃ Z C m b, Segment N Z (j+50) (s+78) C ∧ Ones Z m ∧ 2≤b ∧
      3*orbit Z m+1=2^b*orbit Z (m+1) ∧ (b=2 ∨ A2CertifiedLanding.PaidMeeting N) := by
  obtain ⟨Y,_,yp,yo,tail⟩ := A2H18Q411T96.q411_path (show Q%1024=411 by omega)
  have book : 512*Y=729*Q+925 := tail.book
  let Z := (3*Y+1)/2
  have yz : 2*Z=3*Y+1 := by dsimp [Z]; omega
  have odd : Z%2=1 := by omega
  have edge : Segment Y Z 1 1 1 :=
    ⟨A2Header.Physical.edge yp yo (by omega) odd (by decide) yz.symm,yz⟩
  have major := A2H18WeakT94.bound_after_six oddV lead run len six
  have scaled := congrArg (fun x : Nat => (2:Nat)^68*x) book
  change 2^68*(512*Y)=2^68*(729*Q+925) at scaled
  simp only [Nat.reducePow,Nat.reduceMul,Nat.mul_add] at major scaled
  have height : Y<3*N := by omega
  have budget : 2*(Z+1)≤9*N := by omega
  have divisible : 18∣Z+1 := by omega
  have positive : 0<(Z+1)/18 := by omega
  have full := compose (compose (compose (compose (compose origin lead)
    (run_segment run)) six) tail) edge
  have history : ∃ C, Segment N Z (j+50) (s+78) C :=
    ⟨_, by simpa only [len,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using full⟩
  obtain ⟨C,hist⟩ := history
  obtain ⟨m,b,ones,bmin,fact,result⟩ := first_rupture_or_paid hist positive divisible budget
  exact ⟨Z,C,m,b,hist,ones,bmin,fact,result⟩

end CollatzCharacterBridge.A2Q411F1Adaptive
