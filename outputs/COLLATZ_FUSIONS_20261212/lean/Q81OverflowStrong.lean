import Q81HighConsumers

namespace CollatzCharacterBridge.Q81OverflowStrong

open StagedCylinder (Segment compose)
open A2CertifiedLanding (Descended Landing PaidMeeting)
open Front4bB8Debt (Admitted)

private theorem bits {z q a : Nat} (edge : Segment z q 1 a 1) : 0<q ∧ q%2=1 := by
  rw [←A2Header.physical_endpoint edge.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem scale {z q a d : Nat} (edge : Segment z q 1 a 1) (bound : d≤a) :
    2^d*q≤3*z+1 := by
  rw [←edge.book]
  exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bound)

private theorem history {N Z Q j S B a : Nat} (origin : Segment N Z j S B)
    (edge : Segment Z Q 1 a 1) :
    Segment N Q (j+1) (S+a) (3*B+2^S) := by
  simpa only [Nat.pow_one,Nat.mul_one] using compose origin edge

theorem at_least_five {N Z Q j S B a : Nat} (big : 32≤N) (cap : Z<9*N)
    (origin : Segment N Z j S B) (edge : Segment Z Q 1 a 1) (strong : 5≤a) :
    Descended N := by
  have bound : 32*Q≤3*Z+1 := scale edge strong
  have endpoints := bits edge
  exact ⟨Q,_,_,_,endpoints.1,endpoints.2,by omega,history origin edge⟩

theorem four_window {N Z Q j S B : Nat} (big : 32≤N) (cap : Z<9*N)
    (origin : Segment N Z j S B) (edge : Segment Z Q 1 4 1) :
    Segment N Q (j+1) (S+4) (3*B+2^S) ∧ Q<2*N ∧ Landing N Q := by
  have tag : 16*Q=3*Z+1 := edge.book
  have endpoints := bits edge
  have full := history origin edge
  exact ⟨full,by omega,A2CertifiedLanding.reduce_window_certified
    (by omega) full endpoints.1 endpoints.2 (by omega)⟩

theorem three_window {N Z Q j S B : Nat} (low : 6*N≤Z) (cap : Z<9*N)
    (phase : Z%3=2) (origin : Segment N Z j S B) (edge : Segment Z Q 1 3 1) :
    Segment N Q (j+1) (S+3) (3*B+2^S) ∧ Admitted N Q ∧ Q<4*N ∧ Q-N<Z-N := by
  have tag : 8*Q=3*Z+1 := edge.book
  have endpoints := bits edge
  exact ⟨history origin edge,⟨by omega,by omega,endpoints.2,by omega⟩,
    by omega,Nat.sub_lt_sub_right (by omega) (by omega)⟩

theorem three_then_strong {N Z Q W j S B a : Nat} (big : 32≤N) (cap : Z<9*N)
    (origin : Segment N Z j S B) (edge : Segment Z Q 1 3 1)
    (following : Segment Q W 1 a 1) (live : 3≤a) : PaidMeeting N := by
  have tag : 8*Q=3*Z+1 := edge.book
  exact Q81HighConsumers.pay_quarter (history origin edge) following live (by omega)

end CollatzCharacterBridge.Q81OverflowStrong
