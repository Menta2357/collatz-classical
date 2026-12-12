import Q81GrowingOneDecision

namespace CollatzCharacterBridge.Q81R5Complement

open StagedCylinder (Segment compose)
open Q81RechargeDoseClosure (Settled)
open Front4bB8Weak (Outcome)

set_option maxHeartbeats 600000
set_option maxRecDepth 15000

/-- A physical first edge retains the book from the original seed. -/
theorem first_edge_book {N Y A j S B a : Nat}
    (history : Segment N Y j S B) (edge : Segment Y A 1 a 1) :
    Segment N A (j+1) (S+a) (3*B+2^S) := by
  simpa only [Nat.pow_one, Nat.mul_one] using compose history edge

/-- The valuation-four edge is admitted by the already certified
phase-one bank consumer. No claim is made that this edge occurs. -/
theorem valuation_four {N Q Y A j S B : Nat}
    (large : 2048≤N) (qFloor : 8*N≤Q) (_yFloor : 25*N<Y)
    (yCap : 4*Y<101*N) (_phase : Y%27=20)
    (history : Segment N Y j S B) (edge : Segment Y A 1 4 1) :
    Segment N A (j+1) (S+4) (3*B+2^S) ∧ Settled N Q := by
  have aBook : 16*A=3*Y+1 := by simpa only [Nat.reducePow, Nat.pow_one, Nat.mul_one] using edge.book
  have aPos : 0<A := by
    rw [← A2Header.physical_endpoint edge.physical]
    exact step_pos Y
  have aOdd : A%2=1 := by
    rw [← A2Header.physical_endpoint edge.physical]
    exact step_odd Y
  have aPhase : A%3=1 := by omega
  have aCap : 16*A<81*N+25 := by omega
  have aRank : 3*A+1<2*Q := by omega
  have full := first_edge_book history edge
  exact ⟨full, Q81GrowingOneDecision.finish_phase_one_bank
    (H:=Q) (by omega) (by omega) full aPos aOdd aPhase aCap aRank⟩

/-- A first valuation at least five is strictly below both Q and 3N.
The consumer may return its explicit FrontierBelow alternative. -/
theorem valuation_at_least_five {N Q Y A j S B a : Nat}
    (large : 2048≤N) (qFloor : 8*N≤Q) (_yFloor : 25*N<Y)
    (yCap : 4*Y<101*N) (_phase : Y%27=20)
    (history : Segment N Y j S B) (edge : Segment Y A 1 a 1)
    (strong : 5≤a) :
    Segment N A (j+1) (S+a) (3*B+2^S) ∧ A<Q ∧ A<3*N ∧ Outcome N Q := by
  have aBook : 2^a*A=3*Y+1 := by simpa only [Nat.pow_one, Nat.mul_one] using edge.book
  have powBound : 32≤2^a := by
    simpa only [Nat.reducePow] using
      (Nat.pow_le_pow_right (by decide : (0:Nat)<2) strong)
  have aBound : 32*A≤3*Y+1 := calc
    _ ≤ 2^a*A := Nat.mul_le_mul_right A powBound
    _ = _ := aBook
  have aPos : 0<A := by
    rw [← A2Header.physical_endpoint edge.physical]
    exact step_pos Y
  have aOdd : A%2=1 := by
    rw [← A2Header.physical_endpoint edge.physical]
    exact step_odd Y
  have aSmall : A<3*N := by omega
  have aBelow : A<Q := by omega
  have full := first_edge_book history edge
  exact ⟨full, aBelow, aSmall,
    Front4bB8Weak.consumeUnderThree (by omega) aBelow aSmall aPos aOdd full⟩

/-- At valuation seven or above, the same actual edge already descends
below the original N, with no reset of the physical book. -/
theorem valuation_at_least_seven {N Q Y A j S B a : Nat}
    (_large : 2048≤N) (_qFloor : 8*N≤Q) (_yFloor : 25*N<Y)
    (yCap : 4*Y<101*N) (_phase : Y%27=20)
    (history : Segment N Y j S B) (edge : Segment Y A 1 a 1)
    (strong : 7≤a) :
    Segment N A (j+1) (S+a) (3*B+2^S) ∧ A<N ∧ Outcome N Q := by
  have aBook : 2^a*A=3*Y+1 := by simpa only [Nat.pow_one, Nat.mul_one] using edge.book
  have powBound : 128≤2^a := by
    simpa only [Nat.reducePow] using
      (Nat.pow_le_pow_right (by decide : (0:Nat)<2) strong)
  have aBound : 128*A≤3*Y+1 := calc
    _ ≤ 2^a*A := Nat.mul_le_mul_right A powBound
    _ = _ := aBook
  have aPos : 0<A := by
    rw [← A2Header.physical_endpoint edge.physical]
    exact step_pos Y
  have aOdd : A%2=1 := by
    rw [← A2Header.physical_endpoint edge.physical]
    exact step_odd Y
  have descent : A<N := by omega
  have full := first_edge_book history edge
  exact ⟨full, descent, Or.inl (Or.inl ⟨A, j+1, S+a, 3*B+2^S,
    aPos, aOdd, descent, full⟩)⟩

/-- Consume the physical segment (6,12,3367) supplied by a separate
certificate of six valuation-two edges. The book alone is enough here. -/
theorem six_dose_segment {N Q Y U j S B : Nat}
    (large : 2048≤N) (qFloor : 8*N≤Q) (_yFloor : 25*N<Y)
    (yCap : 4*Y<101*N) (_phase : Y%27=20)
    (history : Segment N Y j S B) (word : Segment Y U 6 12 3367) :
    Segment N U (j+6) (S+12) (729*B+2^S*3367) ∧
      Settled N Q := by
  have uBook : 4096*U=729*Y+3367 := word.book
  have uPhase : U%3=1 := by
    have h := congrArg (fun v : Nat => v%3) uBook
    simpa [Nat.mul_mod, Nat.add_mod] using h
  have uCap : 16*U<81*N+25 := by omega
  have uRank : 3*U+1<2*Q := by omega
  have uEq : orbit Y 6=U := A2Header.physical_endpoint word.physical
  have endEq : step (orbit Y 5)=U := by
    calc
      step (orbit Y 5) = orbit Y (5+1) := by rw [orbit_add]; rfl
      _ = U := by simpa only [Nat.reduceAdd] using uEq
  have uPos : 0<U := by rw [←endEq]; exact step_pos _
  have uOdd : U%2=1 := by rw [←endEq]; exact step_odd _
  have full : Segment N U (j+6) (S+12)
      (729*B+2^S*3367) := by
    simpa only [Nat.reducePow] using compose history word
  exact ⟨full, Q81GrowingOneDecision.finish_phase_one_bank
    (H:=Q) (by omega) (by omega) full uPos uOdd uPhase uCap uRank⟩

end CollatzCharacterBridge.Q81R5Complement
