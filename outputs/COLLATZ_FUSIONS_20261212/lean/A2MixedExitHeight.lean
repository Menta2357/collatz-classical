import A2MixedResidualExit

namespace CollatzCharacterBridge.A2MixedExitHeight

open StagedCylinder (Segment compose)
open A2MixedWordSeparation (Run run_segment)
open A2NormalizedPair (normalize normalize_relation)

/-- The normalized upper bound gives a common height envelope for
every physical order of the supplied pairs. -/
theorem upper_height {word : List Bool} {Q x : Nat} (oddQ : Q%2=1)
    (run : Run word Q x) :
    8^word.length*(x+7) ≤ 9^word.length*(Q+7) := by
  have endpoint := A2Header.physical_endpoint (run_segment run).physical
  have oddx := orbit_odd Q oddQ (2*word.length)
  rw [endpoint] at oddx
  have upper := A2MixedWordSeparation.run_upper run
  have xform : x+7=2*(normalize x+1) := by
    have h := normalize_relation oddx
    omega
  have qform : Q+7=2*(normalize Q+1) := by
    have h := normalize_relation oddQ
    omega
  rw [xform,qform]
  calc
    _ = 2*(8^word.length*(normalize x+1)) := by ac_rfl
    _ ≤ 2*(9^word.length*(normalize Q+1)) := Nat.mul_le_mul_left _ upper
    _ = _ := by ac_rfl

/-- An order-independent sufficient valuation gate for a strict crossing
at the first checked exterior return. The inequality is integer exact. -/
theorem exit_crosses {word : List Bool} {Q x V y a : Nat} (oddQ : Q%2=1)
    (run : Run word Q x) (edge : Segment x y 1 a 1)
    (cut : 3*9^word.length*(Q+7) < 8^word.length*(2^a*V+20)) :
    y<V := by
  by_cases small : y<V
  · exact small
  · have opposite : V≤y := by omega
    have hf := edge.book
    change 2^a*y=3*x+1 at hf
    have high : 2^a*V+20≤3*(x+7) := by
      have h := Nat.mul_le_mul_left (2^a) opposite
      omega
    have lhs := Nat.mul_le_mul_left (8^word.length) high
    have rhs := Nat.mul_le_mul_left 3 (upper_height oddQ run)
    have h₁ : 8^word.length*(3*(x+7))=3*(8^word.length*(x+7)) := by ac_rfl
    have h₂ : 3*(9^word.length*(Q+7))=3*9^word.length*(Q+7) := by ac_rfl
    rw [h₁] at lhs
    rw [h₂] at rhs
    omega

/-- Consume the height cut from the original pivot and transport its full
history through a real strict crossing. -/
theorem consume_height_cut {word : List Bool}
    {N V Q x y j S B L σ C a : Nat}
    (big : 1<N) (odd : V%2=1) (window : V<2*N+1) (oddQ : Q%2=1)
    (origin : Segment N V j S B) (lead : Segment V Q L σ C)
    (run : Run word Q x) (edge : Segment x y 1 a 1)
    (cut : 3*9^word.length*(Q+7) < 8^word.length*(2^a*V+20)) :
    A2FirstCrossingFusion.Paid N ∨
      A2FirstCrossingChronology.LaterResidual N V j S B (L+2*word.length+1) := by
  have tail := compose (compose lead (run_segment run)) edge
  have endpoint := A2Header.physical_endpoint tail.physical
  have hit : A2FirstCrossingFusion.HitsBelow V V (L+2*word.length+1) :=
    ⟨_,Nat.le_refl _,by rw [endpoint]; exact exit_crosses oddQ run edge cut⟩
  exact A2FirstCrossingChronology.chronological_landing big odd window
    (A2FirstCrossingFusion.reduce_first_crossing big odd window origin tail hit)

#print axioms upper_height
#print axioms exit_crosses
#print axioms consume_height_cut

end CollatzCharacterBridge.A2MixedExitHeight
