import Front4bB8B112Reentry

namespace CollatzCharacterBridge.Front4bOverflowBudget

open StagedCylinder (Segment compose)
open A2CertifiedLanding (Descended)

set_option maxHeartbeats 700000
set_option maxRecDepth 16000

def potential (x : Nat) : Nat := 139*x+8453

/-- Each deficit is 4−h for the word (2,3),1^h,2. The physical ledger
    contains the exact local clocks and additive. -/
inductive Block : Nat → Nat → Nat → Prop
  | w4 : Segment x y 7 11 8453 → Block x y 0
  | w3 : Segment x y 6 10 2647 → Block x y 1
  | w2 : Segment x y 5 9 797 → Block x y 2
  | w1 : Segment x y 4 8 223 → Block x y 3
  | w0 : Segment x y 3 7 53 → Block x y 4

/-- Every declared macro starts at or above the same N. A cut below N
    already provides a physical descent independently of the budget. -/
inductive Run (N : Nat) : Nat → Nat → Nat → Nat → Prop
  | nil : Run N x x 0 0
  | snoc : Run N x y r d → N≤y → Block y z e → Run N x z (r+1) (d+e)

private theorem affineBound {A D m p c x y x0 u v : Nat} (floor : x0≤x)
    (book : m*y=p*x+c)
    (slope : A*(u*p)≤D*(u*m))
    (base : A*(u*(p*x0+c)+v*m)<D*(u*m*x0+v*m)) :
    A*(u*y+v)<D*(u*x+v) := by
  obtain ⟨t,split⟩ := Nat.exists_eq_add_of_le floor
  subst x
  have h : m*(A*(u*y+v))<m*(D*(u*(x0+t)+v)) := calc
    _ = A*(u*(p*(x0+t)+c)+v*m) := by
      rw [←book]
      simp only [Nat.mul_add]
      ac_rfl
    _ = (A*(u*p))*t + A*(u*(p*x0+c)+v*m) := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    _ < (D*(u*m))*t + D*(u*m*x0+v*m) :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t slope) base
    _ = _ := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h

private theorem blockBound {x y d : Nat} (floor : 4831≤x) (block : Block x y d) :
    (2048*2187^(6*d))*potential y≤(2187*2048^(6*d))*potential x ∧
    (0<d → (2048*2187^(6*d))*potential y<(2187*2048^(6*d))*potential x) := by
  cases block with
  | w4 seg =>
    have book : 2048*y=2187*x+8453 := seg.book
    have shifted : 2048*potential y=2187*potential x := by
      unfold potential
      omega
    simpa only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one] using
      (⟨Nat.le_of_eq shifted, fun h => False.elim (by omega)⟩ :
        2048*potential y≤2187*potential x ∧
          (0<(0:Nat) → 2048*potential y<2187*potential x))
  | w3 seg =>
    have book : 1024*y=729*x+2647 := seg.book
    have h := affineBound (u:=139) (v:=8453) (A:=2048*2187^(6*1)) (D:=2187*2048^(6*1))
      floor book (by decide) (by decide)
    exact ⟨Nat.le_of_lt h,fun _ => h⟩
  | w2 seg =>
    have book : 512*y=243*x+797 := seg.book
    have h := affineBound (u:=139) (v:=8453) (A:=2048*2187^(6*2)) (D:=2187*2048^(6*2))
      floor book (by decide) (by decide)
    exact ⟨Nat.le_of_lt h,fun _ => h⟩
  | w1 seg =>
    have book : 256*y=81*x+223 := seg.book
    have h := affineBound (u:=139) (v:=8453) (A:=2048*2187^(6*3)) (D:=2187*2048^(6*3))
      floor book (by decide) (by decide)
    exact ⟨Nat.le_of_lt h,fun _ => h⟩
  | w0 seg =>
    have book : 128*y=27*x+53 := seg.book
    have h := affineBound (u:=139) (v:=8453) (A:=2048*2187^(6*4)) (D:=2187*2048^(6*4))
      floor book (by decide) (by decide)
    exact ⟨Nat.le_of_lt h,fun _ => h⟩

private theorem blockClocks {x y d : Nat} (block : Block x y d) :
    d≤4 ∧ ∃ B, Segment x y (7-d) (11-d) B := by
  cases block <;> exact ⟨by decide,_,‹Segment _ _ _ _ _›⟩

private theorem blockPhase {x y d : Nat} (block : Block x y d) : y%9=4 := by
  cases block with
  | w4 seg => have z : 2048*y=2187*x+8453 := seg.book; omega
  | w3 seg => have z : 1024*y=729*x+2647 := seg.book; omega
  | w2 seg => have z : 512*y=243*x+797 := seg.book; omega
  | w1 seg => have z : 256*y=81*x+223 := seg.book; omega
  | w0 seg => have z : 128*y=27*x+53 := seg.book; omega

private theorem scaleComposition {A B C D x y z : Nat} (left : A*y≤B*x) (right : C*z≤D*y) :
    (A*C)*z≤(B*D)*x := calc
  _ = A*(C*z) := by ac_rfl
  _ ≤ A*(D*y) := Nat.mul_le_mul_left A right
  _ = D*(A*y) := by ac_rfl
  _ ≤ D*(B*x) := Nat.mul_le_mul_left D left
  _ = _ := by ac_rfl

private theorem scaleLeft {A B C D x y z : Nat} (left : A*y<B*x) (right : C*z≤D*y)
    (positive : 0<D) : (A*C)*z<(B*D)*x := calc
  _ = A*(C*z) := by ac_rfl
  _ ≤ A*(D*y) := Nat.mul_le_mul_left A right
  _ = D*(A*y) := by ac_rfl
  _ < D*(B*x) := Nat.mul_lt_mul_of_pos_left left positive
  _ = _ := by ac_rfl

private theorem scaleRight {A B C D x y z : Nat} (left : A*y≤B*x) (right : C*z<D*y)
    (positive : 0<A) : (A*C)*z<(B*D)*x := calc
  _ = A*(C*z) := by ac_rfl
  _ < A*(D*y) := Nat.mul_lt_mul_of_pos_left right positive
  _ = D*(A*y) := by ac_rfl
  _ ≤ D*(B*x) := Nat.mul_le_mul_left D left
  _ = _ := by ac_rfl

private theorem factors (x y r d e : Nat) :
    (x^r*y^(6*d))*(x*y^(6*e))=x^(r+1)*y^(6*(d+e)) := by
  rw [Nat.mul_add,Nat.pow_add y (6*d),Nat.pow_succ x r]
  ac_rfl

/-- Weighted accounting on physical concatenations, with strictness
    as soon as one block contributes a positive deficit. -/
theorem runBound {N x y r d : Nat} (large : 4831≤N) (run : Run N x y r d) :
    (2048^r*2187^(6*d))*potential y≤(2187^r*2048^(6*d))*potential x ∧
    (0<d → (2048^r*2187^(6*d))*potential y<(2187^r*2048^(6*d))*potential x) := by
  induction run with
  | nil =>
    simp only [Nat.pow_zero,Nat.mul_zero,Nat.mul_one,Nat.one_mul]
    exact ⟨Nat.le_refl _,fun h => False.elim (by omega)⟩
  | @snoc y r d z e before floor block ih =>
    have part := blockBound (Nat.le_trans large floor) block
    constructor
    · have merge := scaleComposition ih.1 part.1
      rwa [factors,factors] at merge
    · intro hd
      by_cases old : 0<d
      · have positive : 0<2187*2048^(6*e) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
        have merge := scaleLeft (ih.2 old) part.1 positive
        rwa [factors,factors] at merge
      · have positive : 0<2048^r*2187^(6*d) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have merge := scaleRight ih.1 (part.2 (by omega)) positive
        rwa [factors,factors] at merge

/-- The block budget and physical Collatz clocks count different things.
    The exact segment is retained through all mixed concatenations. -/
theorem runClocks {N x y r d : Nat} (run : Run N x y r d) :
    d≤4*r ∧ ∃ C, Segment x y (7*r-d) (11*r-d) C := by
  induction run with
  | nil =>
    have h : Segment x x 0 0 0 := ⟨A2Header.Physical.refl x,by simp⟩
    exact ⟨by decide,0,h⟩
  | @snoc y r d z e before floor block ih =>
    obtain ⟨dd,C,head⟩ := ih
    obtain ⟨de,B,localWord⟩ := blockClocks block
    have whole := compose head localWord
    rw [show (7*r-d)+(7-e)=7*(r+1)-(d+e) by omega,
      show (11*r-d)+(11-e)=11*(r+1)-(d+e) by omega] at whole
    exact ⟨by omega,_,whole⟩

private theorem unscale {x y r d : Nat}
    (bound : (2048^r*2187^(6*d))*potential y<(2187^r*2048^(6*d))*potential x)
    (price : r≤6*d) : y<x := by
  let k := 6*d-r
  have rearrange : 6*d=r+k := by dsimp [k]; omega
  rw [rearrange,Nat.pow_add 2187,Nat.pow_add 2048] at bound
  have left : (2048^r*(2187^r*2187^k))*potential y=
      (2048^r*2187^r)*(2187^k*potential y) := by ac_rfl
  have right : (2187^r*(2048^r*2048^k))*potential x=
      (2048^r*2187^r)*(2048^k*potential x) := by ac_rfl
  have scaled : (2048^r*2187^r)*(2187^k*potential y)<
      (2048^r*2187^r)*(2048^k*potential x) := by
    rwa [left,right] at bound
  have strict := Nat.lt_of_mul_lt_mul_left scaled
  have coeff : 2048^k≤2187^k := Nat.pow_le_pow_left (by decide) k
  have smaller := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le strict (Nat.mul_le_mul_right (potential x) coeff))
  unfold potential at smaller
  omega

/-- The terminal may exceed every bounded height window used before.
    At a physical next-two phase, the budget returns a strict rank drop
    with the original book, or gives descent below N. -/
theorem weightedReturn {N x y r d j S B : Nat} (large : 4831≤N) (nonempty : 0<r)
    (price : r≤6*d) (starts : N≤x) (nextTwo : y%8=1)
    (origin : Segment N x j S B) (run : Run N x y r d) :
    y<x ∧ (Descended N ∨
      ∃ j' S' B', N≤y ∧ y%8=1 ∧ y%9=4 ∧ y-N<x-N ∧ Segment N y j' S' B') := by
  have smaller := unscale ((runBound large run).2 (by omega)) price
  obtain ⟨_,_,path⟩ := runClocks run
  have hist := compose origin path
  refine ⟨smaller,?_⟩
  by_cases below : y<N
  · exact Or.inl ⟨y,_,_,_,by omega,by omega,below,hist⟩
  · have phase : y%9=4 := by
      cases run with
      | nil => omega
      | snoc _ _ block => exact blockPhase block
    exact Or.inr ⟨_,_,_,by omega,nextTwo,phase,by omega,hist⟩

#print axioms runBound
#print axioms runClocks
#print axioms weightedReturn

end CollatzCharacterBridge.Front4bOverflowBudget
