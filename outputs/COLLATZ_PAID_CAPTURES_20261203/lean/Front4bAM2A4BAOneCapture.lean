import Front4bAM2A4BAOne
import A2H18Q4841883Residuals
import A2FiveTwoBridge

namespace CollatzCharacterBridge.Front4bAM2A4BAOneCapture

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open A2CertifiedLanding (PaidMeeting)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxRecDepth 16000

/-- For b=8, the phase H=243v+38 supports a smaller source
    W=(H−2)/3 through any shared run of ones and any strong break. -/
theorem eighthAfterOnes {N G H v j S B r d : Nat} (height : 32*G<163*N)
    (link : G=432*v+67) (odd : v%2=1) (tail : Segment G H 2 4 5)
    (history : Segment N G j S B)
    (run : Ones H r) (strong : 3≤d)
    (breakBook : 3*orbit H r+1=2^d*orbit H (r+1)) :
    A2FirstCrossingFusion.Paid N := by
  have book : 16*H=9*G+5 := tail.book
  have shape : H=243*v+38 := by omega
  refine A2H18Q4841883Residuals.third_capture (compose history tail)
    (by omega) (by omega) (by omega) (by omega) run strong breakBook

/-- A single shorter inverse at the b=6 boundary a=5.
    The original can still be above N at the common endpoint. -/
theorem sixthFive {N G H Q v j S B : Nat}
    (height : 32*G<163*N) (link : G=108*v+67)
    (history : Segment N G j S B) (first : Segment G H 2 2 5)
    (last : Segment H Q 1 5 1) (qp : 0<Q) (qo : Q%2=1) :
    PaidMeeting N := by
  have hb : 4*H=9*G+5 := first.book
  have qb : 32*Q=3*H+1 := last.book
  let w := (H-5)/16
  have hw : 0<w ∧ w%2=1 ∧ w<N ∧ 2*Q=3*w+1 := by dsimp [w]; omega
  have source : Segment w Q 1 1 1 :=
    ⟨A2Header.Physical.edge hw.1 hw.2.1 qp qo (by decide) hw.2.2.2.symm,
      hw.2.2.2⟩
  exact ⟨w,Q,_,_,_,_,_,_,hw.1,hw.2.1,hw.2.2.1,qp,qo,
    compose (compose history first) last,source⟩

/-- Move three of the original ones into the source price.
    A real (2,12,c) after p+3 ones then meets this source. -/
theorem sixthLate {N G K Q j S B p c : Nat}
    (gp : 0<G) (go : G%2=1) (height : 32*G<163*N)
    (hist : Segment N G j S B) (run : Ones G (p+3))
    (two : 3*orbit G (p+3)+1=4*orbit G (p+3+1))
    (connector : Segment (orbit G (p+3)) K 2 14 7)
    (last : Segment K Q 1 c 1) (qp : 0<Q) (qo : Q%2=1) :
    PaidMeeting N := by
  obtain ⟨d,dp,_,reserve⟩ := A2FiveTwoBridge.reserve_of_ones_two go run two
  let w := 2^(p+1)*d-1
  have prod : 0<2^p*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
  have even : 2^(p+1)*d=2*(2^p*d) := by rw [Nat.pow_succ]; ac_rfl
  have wd : w+1=2^(p+1)*d := by dsimp [w]; omega
  have gshift : G+1=8*(w+1) := by
    rw [reserve,wd,show p+3+1=(p+1)+3 by omega,Nat.pow_add]
    change (2^(p+1)*8)*d=8*(2^(p+1)*d)
    ac_rfl
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have small : w<N := by omega
  have wRun : orbit w p=2*3^p*d-1 ∧ Ones w p := FixedSourceRun.ones_prefix p d dp
  have physicalG : G=2^(p+3+1)*d-1 := by omega
  have gRun := (FixedSourceRun.ones_prefix (p+3) d dp).1
  rw [←physicalG] at gRun
  rw [Nat.pow_add] at gRun
  have gscale : 2*(3^p*3^3)*d=27*(2*3^p*d) := by
    change 2*(3^p*27)*d=27*(2*3^p*d)
    ac_rfl
  rw [gscale] at gRun
  have live : 0<2*3^p*d :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) dp
  have aligned : orbit G (p+3)=27*orbit w p+26 := by omega
  have endBook : 16384*K=9*orbit G (p+3)+7 := connector.book
  have qBook : 2^c*Q=3*K+1 := last.book
  have exchange : 2^(14+c)*Q=729*orbit w p+17107 := by
    rw [Nat.pow_add, Nat.mul_assoc,qBook]
    calc
      16384*(3*K+1) = 3*(16384*K)+16384 := by
        rw [Nat.mul_add, Nat.mul_one]
        congr 1 <;> ac_rfl
      _ = 3*(9*orbit G (p+3)+7)+16384 := by rw [endBook]
      _ = 27*orbit G (p+3)+16405 := by rw [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
      _ = 729*orbit w p+17107 := by rw [aligned,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
  have meet := compile_word [5,1,2,3,1,c+2] (orbit_pos _ wp _) (orbit_odd _ wo _) qp qo
    (by simp [ValWord]) (by
      simp only [A2SecondSwitchWordCompiler.total,A2SecondSwitchWordCompiler.cost,
        List.length_cons,List.length_nil,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,
        Nat.add_zero,Nat.mul_zero]
      rw [show 5+(1+(2+(3+(1+(c+2)))))=14+c by omega]
      exact exchange)
  exact ⟨w,Q,_,_,_,_,_,_,wp,wo,small,qp,qo,
    compose (compose (compose hist (A2HalfAdaptive.ones_segment G (p+3) gp go run))
      connector) last, compose (A2HalfAdaptive.ones_segment w p wp wo wRun.2) meet⟩

/-- The low b=8 connector (1,1,2,1) preserves the history.
    Its following physical exponent pays or returns to A2 when it is at least four. -/
theorem eighthLowNext {N X G H Y Q j S B d : Nat} (large : 4831≤N)
    (height : 32*G<163*N) (pivot : 2*N+1<X)
    (history : Segment N G j S B) (first : Segment G H 2 4 5)
    (weak : Segment H Y 4 5 73) (next : Segment Y Q 1 d 1)
    (strength : 4≤d) (qp : 0<Q) (qo : Q%2=1) :
    (5≤d → Q<N) ∧
      (A2CertifiedLanding.Descended N ∨ PaidMeeting N ∨ A2BoundedReducer.RemainingBelow N X) := by
  have h : 16*H=9*G+5 := first.book
  have y : 32*Y=81*H+73 := weak.book
  have combined : 512*Y=729*G+1573 := by omega
  have low : Y<8*N := by
    clear h y
    omega
  have fact : 2^d*Q=3*Y+1 := next.book
  have atLeast16 : 16≤2^d := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strength
  have q16 := Nat.mul_le_mul_right Q atLeast16
  rw [fact] at q16
  have qWin : Q<2*N+1 := by omega
  have total := compose (compose (compose history first) weak) next
  refine ⟨?_,?_⟩
  · intro strong
    have atLeast32 : 32≤2^d := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
    have q32 := Nat.mul_le_mul_right Q atLeast32
    rw [fact] at q32
    omega
  · rcases A2CertifiedLanding.reduce_window_certified (by omega : 1<N) total qp qo qWin with hd|hm|hp
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (A2BoundedReducer.remaining_strict hp (by omega)))

/-- The three b=6,7,8 boundary words share both clocks. Once the
    returning terminal satisfies the same entry congruence, it has a
    strict rank drop without erasing the history from N. -/
theorem commonReentry {N X Y j S B C : Nat} (large : 4831≤N) (guard : N≤X)
    (origin : Segment N X j S B) (tail : Segment X Y 25 40 C)
    (cost : C≤5151746667823) (entry : Y%131072=24571) :
    Segment N Y (j+25) (S+40) (3^25*B+2^S*C) ∧ 128*Y≤99*X ∧
      Y%131072=24571 ∧ (Y<N ∨ (N≤Y ∧ Y-N<X-N)) := by
  have eq : 1099511627776*Y=847288609443*X+C := tail.book
  have stepBound : 128*Y≤99*X := by
    clear origin tail entry
    omega
  exact ⟨compose origin tail,stepBound,entry,by omega⟩

#print axioms eighthAfterOnes
#print axioms sixthFive
#print axioms sixthLate
#print axioms eighthLowNext
#print axioms commonReentry

end CollatzCharacterBridge.Front4bAM2A4BAOneCapture
