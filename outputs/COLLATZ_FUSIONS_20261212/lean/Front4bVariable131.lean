import Front4bW46W3TailOnes
import Front4bRechargeReturn

namespace CollatzCharacterBridge.Front4bVariable131

open FixedSourceRun (Ones)
open StagedCylinder (Segment compose)
open Front4bPeriodicWeakRepeat (affinePhysicalRepeat historyCost reserveStep)

set_option maxHeartbeats 500000

def coordinate (x : Nat) : Nat := (x+1)/18
def additive (h : Nat) : Nat := 3^(h+2)+2^(h+1)
def reserve (h x : Nat) : Nat := (3^(h+2)-2^(h+4))*x+additive h

theorem coordinateFacts {x : Nat} (odd : x%2=1) (phase : x%9=8) :
    x+1=18*coordinate x ∧ 0<coordinate x := by
  unfold coordinate
  omega

private theorem transitionCost (h : Nat) :
    9*(3^h-2^h)+2^h*11=additive h := by
  have order : (2:Nat)^h≤3^h := Nat.pow_le_pow_left (by decide) h
  unfold additive
  rw [Nat.pow_add 3 h 2,Nat.pow_succ 2 h]
  change 9*(3^h-2^h)+2^h*11=3^h*9+2^h*2
  omega

private theorem shiftedBook {x y h : Nat} (path : Segment x y (h+2) (h+4) (additive h)) :
    2^(h+4)*(y+1)=3^(h+2)*(x+1)+18*2^h := by
  rw [Nat.mul_add (2^(h+4)) y 1,Nat.mul_one,path.book,
    Nat.mul_add (3^(h+2)) x 1,Nat.mul_one]
  unfold additive
  rw [Nat.pow_add 2 h 4,Nat.pow_succ 2 h]
  change 3^(h+2)*x+(3^(h+2)+2^h*2)+2^h*16=3^(h+2)*x+3^(h+2)+18*2^h
  omega

/-- The actual h ones and (3,1) preserve the phase eight mod nine.
    The physical book and the new coordinate describe the same two cuts. -/
theorem transition {x y h : Nat} (odd : x%2=1) (phase : x%9=8)
    (run : Ones x h) (tail : Segment (orbit x h) y 2 4 11) :
    Segment x y (h+2) (h+4) (additive h) ∧ y%2=1 ∧ y%9=8 ∧
      2^(h+4)*coordinate y=3^(h+2)*coordinate x+2^h := by
  have path : Segment x y (h+2) (h+4) (9*(3^h-2^h)+2^h*11) :=
    compose (A2HalfAdaptive.ones_segment x h (by omega) odd run) tail
  rw [transitionCost] at path
  have yo : y%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical]
    exact step_odd _
  have tailBook : 16*y=9*orbit x h+11 := tail.book
  have yPhase : y%9=8 := by omega
  have xShift := (coordinateFacts odd phase).1
  have yShift := (coordinateFacts yo yPhase).1
  refine ⟨path,yo,yPhase,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(18:Nat))
  calc
    _ = 2^(h+4)*(y+1) := by rw [yShift]; ac_rfl
    _ = 3^(h+2)*(x+1)+18*2^h := shiftedBook path
    _ = _ := by rw [xShift,Nat.mul_add]; ac_rfl

/-- The change of coordinate does not alter the starting seed or its
    original clock and additive. -/
theorem afterTransition {N x y h j S B : Nat} (odd : x%2=1) (phase : x%9=8)
    (origin : Segment N x j S B) (run : Ones x h) (tail : Segment (orbit x h) y 2 4 11) :
    Segment N y (j+(h+2)) (S+(h+4)) (3^(h+2)*B+2^S*additive h) ∧
      y%2=1 ∧ y%9=8 ∧ 2^(h+4)*coordinate y=3^(h+2)*coordinate x+2^h := by
  obtain ⟨word,yo,yPhase,book⟩ := transition odd phase run tail
  exact ⟨compose origin word,yo,yPhase,book⟩

theorem fixedExpands {h : Nat} (length : 2≤h) : (2:Nat)^(h+4)<3^(h+2) := by
  rw [show h+4=6+(h-2) by omega,show h+2=4+(h-2) by omega,
    Nat.pow_add 2 6 (h-2),Nat.pow_add 3 4 (h-2)]
  change 64*2^(h-2)<81*3^(h-2)
  have positive : 0<(2:Nat)^(h-2) := Nat.pow_pos (by decide)
  have compare := Nat.pow_le_pow_left (by decide : 2≤3) (h-2)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 64<81) positive)
    (Nat.mul_le_mul_left 81 compare)

private theorem additivePositive (h : Nat) : 0<additive h :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<(3:Nat))) (Nat.le_add_right _ _)

/-- The fixed-h homogeneous reserve transfers along an actual macro. -/
theorem reserveTransfer {x y h : Nat} (length : 2≤h)
    (word : Segment x y (h+2) (h+4) (additive h)) :
    2^(h+4)*reserve h y=3^(h+2)*reserve h x :=
  reserveStep (Nat.le_of_lt (fixedExpands length)) word

/-- Each repetition of the very same h consumes h+4 dyadic units,
    while the total physical history from N is still composed exactly. -/
theorem fixedRepeat {N h j S B r : Nat} (length : 2≤h) (cuts : Nat → Nat)
    (origin : Segment N (cuts 0) j S B)
    (steps : ∀ i<r, Segment (cuts i) (cuts (i+1)) (h+2) (h+4) (additive h)) :
    2^((h+4)*r)∣reserve h (cuts 0) ∧ 2^((h+4)*r)≤reserve h (cuts 0) ∧
      Segment N (cuts r) (j+(h+2)*r) (S+(h+4)*r) (historyCost (h+2) (h+4) (additive h) S B r) :=
  affinePhysicalRepeat (Nat.le_of_lt (fixedExpands length)) (additivePositive h) cuts origin steps

theorem noInfiniteFixed {N h j S B : Nat} (length : 2≤h) (cuts : Nat → Nat)
    (origin : Segment N (cuts 0) j S B)
    (steps : ∀ i, Segment (cuts i) (cuts (i+1)) (h+2) (h+4) (additive h)) : False :=
  Front4bRechargeReturn.noInfinitePeriod (by omega) (Nat.le_of_lt (fixedExpands length))
    (additivePositive h) cuts origin steps

/-- The output's inverse signature gives an exact power of three whenever
    the input coordinate is prime to three. -/
theorem inverseSignature {h u v : Nat} (start : u%3≠0)
    (book : 2^(h+4)*v=3^(h+2)*u+2^h) :
    ∃ t, u=2^h*t ∧ t%3≠0 ∧ 16*v=3^(h+2)*t+1 ∧
      3^(h+2)∣16*v-1 ∧ ¬3^(h+3)∣16*v-1 := by
  have scaled : 2^h*(16*v)=3^(h+2)*u+2^h := by
    rw [Nat.pow_add 2 h 4,Nat.mul_assoc] at book
    exact book
  have product : 2^h*(16*v-1)=3^(h+2)*u := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,scaled]
    omega
  have multiple : 2^h∣3^(h+2)*u := ⟨_,product.symm⟩
  have coprime : Nat.gcd (2^h) (3^(h+2))=1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 2 3=1)
  have divided := Nat.dvd_gcd_mul_iff_dvd_mul.mpr multiple
  rw [coprime,Nat.one_mul] at divided
  obtain ⟨t,form⟩ := divided
  have tUnit : t%3≠0 := by
    intro divisible
    apply start
    rw [form,Nat.mul_mod,divisible,Nat.mul_zero]
  have residual : 16*v=3^(h+2)*t+1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(2:Nat)))
    rw [scaled,form,Nat.mul_add,Nat.mul_one]
    congr 1
    ac_rfl
  have valuation : 16*v-1=3^(h+2)*t := by omega
  refine ⟨t,form,tUnit,residual,⟨t,valuation⟩,?_⟩
  rintro ⟨d,extra⟩
  rw [valuation,show h+3=(h+2)+1 by omega,Nat.pow_succ 3 (h+2),Nat.mul_assoc] at extra
  have bad := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<(3:Nat))) extra
  omega

end CollatzCharacterBridge.Front4bVariable131

#print axioms CollatzCharacterBridge.Front4bVariable131.coordinateFacts
#print axioms CollatzCharacterBridge.Front4bVariable131.transition
#print axioms CollatzCharacterBridge.Front4bVariable131.afterTransition
#print axioms CollatzCharacterBridge.Front4bVariable131.fixedExpands
#print axioms CollatzCharacterBridge.Front4bVariable131.reserveTransfer
#print axioms CollatzCharacterBridge.Front4bVariable131.fixedRepeat
#print axioms CollatzCharacterBridge.Front4bVariable131.noInfiniteFixed
#print axioms CollatzCharacterBridge.Front4bVariable131.inverseSignature
