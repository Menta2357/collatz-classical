import Front4bAM2A4B
import A2SecondSwitchExit

namespace CollatzCharacterBridge.Front4bAM2A4BAOne

open A2BoundedReducer (RemainingBelow remaining_strict)
open A2CertifiedLanding (Descended PaidMeeting reduce_window_certified)
open A2Header (physical_endpoint)
open A2NormalizedPair (PairA a_certificate)
open A2SecondSwitchWordCompiler (compile_word)
open StagedCylinder (Segment compose)

private theorem endpointBits {x y j S B : Nat} (history : Segment x y j S B) (live : 0<j) :
    0<y ∧ y%2=1 := by
  rw [←physical_endpoint history.physical,show j=(j-1)+1 by omega]
  exact ⟨step_pos _,step_odd _⟩

def quarterSource (F : Nat) : Nat := (4*F-251)/27

/-- The A^4 B book supplies the integral, positive odd source for the
    established quarter bridge, with its price against the original N. -/
theorem quarterBridge {N Z F G j S B : Nat} (floor : 70≤F) (height : 2*Z<5*N)
    (aFourB : Segment Z F 10 15 139597) (origin : Segment N F j S B) (pair : PairA F G) :
    let w := quarterSource F
    0<w ∧ w%2=1 ∧ w<N ∧ 4*F=27*w+251 ∧
      Segment N G (j+2) (S+3) (9*B+2^S*5) ∧
      ∃ b v, 5≤b ∧ v%2=1 ∧ Segment w v 2 (1+b) 5 ∧ G=27*2^(b-4)*v+67 := by
  dsimp only
  let w := quarterSource F
  have book : 32768*F=59049*Z+139597 := aFourB.book
  have phase : F%27=2 := by omega
  have linked : 4*F=27*w+251 := by unfold w quarterSource; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have small : w<N := by omega
  obtain ⟨fp,fo⟩ := endpointBits aFourB (by decide)
  obtain ⟨b,v,bl,vo,src,rel,_⟩ := A2SecondSwitchExit.quarter_a fp fo wp linked pair
  exact ⟨wp,wo,small,linked,compose origin (a_certificate fp fo pair).1,b,v,bl,vo,src,rel⟩

/-- A physical (1) immediately after G excludes b=5 and produces the
    shifted next cut on which the remaining valuation is read. -/
theorem afterOneCoordinate {G H b v : Nat} (lower : 5≤b) (odd : v%2=1)
    (link : G=27*2^(b-4)*v+67) (one : Segment G H 1 1 1) :
    6≤b ∧ H=81*2^(b-5)*v+101 := by
  obtain ⟨_,ho⟩ := endpointBits one (by decide)
  have oneBook : 2*H=3*G+1 := one.book
  have notFive : b≠5 := by
    intro equal
    subst b
    change G=54*v+67 at link
    omega
  have bound : 6≤b := by omega
  have powers : 2^(b-4)=2*2^(b-5) := by
    rw [show b-4=(b-5)+1 by omega,Nat.pow_succ]
    exact Nat.mul_comm _ _
  have factor (t : Nat) : 27*(2*t)*v=54*(t*v) := by
    change 27*(2*t)*v=(27*2)*(t*v)
    ac_rfl
  rw [powers,factor] at link
  have simplify : 81*2^(b-5)*v=81*(2^(b-5)*v) := Nat.mul_assoc _ _ _
  rw [simplify]
  exact ⟨bound,by omega⟩

private theorem singleton {H Q a : Nat} (hp : 0<H) (ho : H%2=1)
    (qp : 0<Q) (qo : Q%2=1) (live : 1≤a) (book : 2^a*Q=3*H+1) :
    Segment H Q 1 a 1 :=
  compile_word [a] hp ho qp qo (by intro d hd; simp at hd; omega) book

/-- The three lower valuation cases have exact physical endpoints. -/
theorem afterOneLow {G H b v : Nat} (lower : 5≤b) (odd : v%2=1)
    (link : G=27*2^(b-4)*v+67) (one : Segment G H 1 1 1) :
    (b=6 → Segment H (243*v+152) 1 1 1) ∧
      (b=7 → Segment H (243*v+76) 1 2 1) ∧
      (b=8 → Segment H (243*v+38) 1 3 1) := by
  obtain ⟨hp,ho⟩ := endpointBits one (by decide)
  have shape := (afterOneCoordinate lower odd link one).2
  refine ⟨?_,?_,?_⟩
  · intro equal
    rw [equal] at shape
    change H=162*v+101 at shape
    exact singleton hp ho (by omega) (by omega) (by decide) (by omega)
  · intro equal
    rw [equal] at shape
    change H=324*v+101 at shape
    exact singleton hp ho (by omega) (by omega) (by decide) (by omega)
  · intro equal
    rw [equal] at shape
    change H=648*v+101 at shape
    exact singleton hp ho (by omega) (by omega) (by decide) (by omega)

private theorem addOne {G H Q a : Nat} (one : Segment G H 1 1 1) (next : Segment H Q 1 a 1) :
    Segment G Q 2 (1+a) 5 := compose one next

/-- On b=9 the genuine second valuation is at least five, so the
    original odd-map orbit descends after these two further returns. -/
theorem afterOneNine {N G H v j S B : Nat} (large : 4831≤N) (odd : v%2=1)
    (height : 32*G<163*N) (link : G=27*2^(9-4)*v+67)
    (origin : Segment N G j S B) (one : Segment G H 1 1 1) :
    ∃ a, 5≤a ∧ step H<N ∧ 2^(a-4)*step H=243*v+19 ∧
      Segment N (step H) (j+2) (S+(1+a)) (9*B+2^S*5) ∧ Descended N := by
  obtain ⟨hp,ho⟩ := endpointBits one (by decide)
  have shape : H=1296*v+101 := (afterOneCoordinate (by decide) odd link one).2
  have divisible : 2^5 ∣ 3*H+1 := by
    change 32 ∣ 3*H+1
    exact ⟨(243*v+19)/2,by omega⟩
  obtain ⟨a,ap,factor⟩ := P5R3S5.actual_step_factor H ho
  have exactReserve := (P5R3S5.exact_reserve (step_odd H) factor).2
  have strong : 5≤a := by
    by_cases sufficient : 5≤a
    · exact sufficient
    · exact (exactReserve (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : a+1≤5)) divisible)).elim
  have part : 2^(a-4)*step H=243*v+19 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(16:Nat))
    have power : 16*2^(a-4)=2^a := by
      change 2^4*2^(a-4)=2^a
      rw [←Nat.pow_add,show 4+(a-4)=a by omega]
    rw [←Nat.mul_assoc,power,←factor]
    omega
  have next := P5R3S5.step_segment H a hp ho ap factor
  have tail := addOne one next
  have combined : 2^(1+a)*step H=9*G+5 := tail.book
  have bound := Nat.mul_le_mul_right (step H)
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 6≤1+a))
  rw [combined] at bound
  have below : step H<N := by omega
  have history := compose origin tail
  exact ⟨a,strong,below,part,history,⟨step H,_,_,_,step_pos _,step_odd _,below,history⟩⟩

def fourCut (b v : Nat) : Nat := 243*2^(b-9)*v+19

/-- On b≥10 the next physical return has valuation exactly four. -/
theorem afterOneHighWord {G H b v : Nat} (high : 10≤b) (odd : v%2=1)
    (link : G=27*2^(b-4)*v+67) (one : Segment G H 1 1 1) :
    Segment H (fourCut b v) 1 4 1 := by
  obtain ⟨hp,ho⟩ := endpointBits one (by decide)
  have shape := (afterOneCoordinate (by omega) odd link one).2
  have scale : 2^(b-5)=16*2^(b-9) := by
    rw [show b-5=4+(b-9) by omega,Nat.pow_add 2 4 (b-9)]
  have factorFour (t : Nat) : 81*(16*t)*v=1296*(t*v) := by
    change 81*(16*t)*v=(81*16)*(t*v)
    ac_rfl
  rw [scale,factorFour] at shape
  have even : 243*2^(b-9)*v=2*(243*2^(b-10)*v) := by
    rw [show b-9=(b-10)+1 by omega,Nat.pow_succ]
    ac_rfl
  have cut : fourCut b v=243*(2^(b-9)*v)+19 := by unfold fourCut; rw [Nat.mul_assoc]
  exact singleton hp ho (by unfold fourCut; omega) (by unfold fourCut; omega)
    (by decide) (by rw [cut]; omega)

/-- The valuation-four endpoint is inside the A2 window. The certified
    reducer returns descent, payment, or a physical remainder below X. -/
theorem afterOneHigh {N X G H b v j S B : Nat} (large : 4831≤N) (high : 10≤b)
    (odd : v%2=1) (height : 32*G<163*N) (pivot : 2*N+1<X)
    (link : G=27*2^(b-4)*v+67) (origin : Segment N G j S B)
    (one : Segment G H 1 1 1) :
    Segment N (fourCut b v) (j+2) (S+5) (9*B+2^S*5) ∧
      16*fourCut b v<23*N ∧
      (Descended N ∨ PaidMeeting N ∨ RemainingBelow N X) := by
  have tail := addOne one (afterOneHighWord high odd link one)
  have history := compose origin tail
  have book : 32*fourCut b v=9*G+5 := tail.book
  have numeric {N G Q : Nat} (size : 4831≤N) (upper : 32*G<163*N)
      (affine : 32*Q=9*G+5) : 16*Q<23*N ∧ Q<2*N+1 := by omega
  obtain ⟨limit,inside⟩ := numeric large height book
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  have landing := reduce_window_certified (by omega) history qp qo inside
  refine ⟨history,limit,?_⟩
  rcases landing with desc | paid | residual
  · exact Or.inl desc
  · exact Or.inr (Or.inl paid)
  · exact Or.inr (Or.inr (remaining_strict residual (Nat.lt_trans inside pivot)))

end CollatzCharacterBridge.Front4bAM2A4BAOne

#print axioms CollatzCharacterBridge.Front4bAM2A4BAOne.quarterBridge
#print axioms CollatzCharacterBridge.Front4bAM2A4BAOne.afterOneCoordinate
#print axioms CollatzCharacterBridge.Front4bAM2A4BAOne.afterOneLow
#print axioms CollatzCharacterBridge.Front4bAM2A4BAOne.afterOneNine
#print axioms CollatzCharacterBridge.Front4bAM2A4BAOne.afterOneHighWord
#print axioms CollatzCharacterBridge.Front4bAM2A4BAOne.afterOneHigh
