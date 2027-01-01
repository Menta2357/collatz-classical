import A2H18Q8603
import A2FirstCrossingChronology

namespace CollatzCharacterBridge.A2H18Q123291Readmission

open A2MixedWordSeparation (Run cost run_segment)
open A2FirstCrossingFusion (Admitted HitsBelow Paid reduce_first_crossing)
open A2FirstCrossingChronology (LaterResidual chronological_landing)
open StagedCylinder (Segment compose)

theorem crossing_books {word : List Bool} {N V Q0 z Q B : Nat}
    (big : 1<N) (large : 1000≤V) (odd : V%2=1)
    (origin : Segment N V 46 72 B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1)
    (phase : Q%524288=123291) :
    ∃ L, let C := 3^11*(3^37*881+2^8*(3*cost word+2^54))+2^68*420871
      Segment V L 54 86 C ∧ Segment N L 100 158 (3^54*B+2^72*C) ∧ N<L ∧ L<V := by
  obtain ⟨L,last,cross⟩ := A2H18Q8603.c_three_d_two_crosses_pivot
    (A2H18T93Fusion.first_break_bound large odd lead run len six) phase
  let C := 3^11*(3^37*881+2^8*(3*cost word+2^54))+2^68*420871
  have toQ := compose lead (compose (run_segment run) six)
  have fromPivot : Segment V L 54 86 C := by
    simpa only [C,len,Nat.reduceMul,Nat.reduceAdd,Nat.add_assoc,Nat.pow_one,Nat.mul_one]
      using compose toQ last
  have fromSeed : Segment N L 100 158 (3^54*B+2^72*C) := compose origin fromPivot
  have coefficient : (2:Nat)^158 < 3^100 := by decide
  have strict : (2:Nat)^158*N < 3^100*N :=
    Nat.mul_lt_mul_of_pos_right coefficient (by omega)
  have bound : 3^100*N ≤ 2^158*L := by
    rw [fromSeed.book]
    exact Nat.le_add_right _ _
  exact ⟨L,fromPivot,fromSeed,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le strict bound),cross⟩

theorem paid_or_readmitted {word : List Bool} {N V Q0 z Q B : Nat}
    (big : 1<N) (large : 1000≤V) (odd : V%2=1) (window : V<2*N+1)
    (origin : Segment N V 46 72 B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1)
    (phase : Q%524288=123291) :
    Paid N ∨ LaterResidual N V 46 72 B 54 := by
  obtain ⟨L,fromPivot,_,_,cross⟩ := crossing_books big large odd origin lead run len six phase
  have hit : HitsBelow V V 54 :=
    ⟨54,Nat.le_refl _,by rwa [A2Header.physical_endpoint fromPivot.physical]⟩
  exact chronological_landing big odd window (reduce_first_crossing big odd window origin fromPivot hit)

/-- After the initial crossing, producer coverage is needed only below
    the initial pivot and after its original clock. -/
theorem paid_of_local_producer {N V j s B len : Nat}
    (big : 1<N) (start : Paid N ∨ LaterResidual N V j s B len)
    (produce : ∀ x i a D, x<V → j<i → Admitted N x i a D →
      Paid N ∨ ∃ z k b E, Segment x z k b E ∧ HitsBelow x x k) : Paid N := by
  have finish : ∀ x i a D, x<V → j<i → Admitted N x i a D → Paid N := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro i a D under later state
      rcases produce x i a D under later state with paid | ⟨z,k,b,E,tail,hit⟩
      · exact paid
      obtain ⟨_,odd,window,history,_⟩ := state
      have outcome := chronological_landing big odd window
        (reduce_first_crossing big odd window history tail hit)
      rcases outcome with paid | next
      · exact paid
      obtain ⟨_,_,_,u,i',a',D',_,_,_,_,_,_,_,_,_,_,_,_,clock,rank,admitted⟩ := next
      have smaller := (Nat.sub_lt_sub_iff_right admitted.1).mp rank
      exact ih u smaller i' a' D' (Nat.lt_trans smaller under) (Nat.lt_trans later clock) admitted
  rcases start with paid | next
  · exact paid
  obtain ⟨_,_,_,u,i,a,D,_,_,_,_,_,_,_,_,_,_,_,_,clock,rank,admitted⟩ := next
  exact finish u i a D ((Nat.sub_lt_sub_iff_right admitted.1).mp rank) clock admitted

end CollatzCharacterBridge.A2H18Q123291Readmission
