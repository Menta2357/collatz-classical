import Q81PureHighThree

namespace CollatzCharacterBridge.Q81RechargeHighTwo

open StagedCylinder (Segment compose)
open Q81PureHighThree (Band)

set_option maxHeartbeats 1500000

/-- High checkpoints at which a completed short valuation-three
connector has restored the ternary phase. -/
def High (N U : Nat) : Prop := Band N U ∧ U%27=26

/-- The two original pure connectors and the two completed recharges.
The strict rank conclusion below needs only the new mixed books. -/
def Hop (N U Q : Nat) : Prop :=
  High N U ∧ High N Q ∧
    (Segment U Q 3 5 49 ∨ Segment U Q 4 6 179 ∨
      Segment U Q 5 8 527 ∨ Segment U Q 5 8 581)

private theorem bits {x y k S C : Nat} (path : Segment x y k S C) (live : 0<k) :
    0<y ∧ y%2=1 := by
  have terminal := A2Header.physical_endpoint path.physical
  rw [show k=k-1+1 by omega,orbit_add] at terminal
  rw [←terminal]
  exact ⟨step_pos _,step_odd _⟩

private theorem mixed_rank {N U Q k R C : Nat}
    (large : 32≤N) (high : High N U) (path : Segment U Q k R C)
    (margin : 256*Q≤243*U+581) (phase : Q%27=26) :
    N≤Q → Q<U ∧ Q%27=26 ∧ Q-N<U-N ∧ B8ExactBalance.covers U k R C := by
  intro above
  obtain ⟨lo,hi⟩ := high.1
  have smaller : Q<U := by omega
  exact ⟨smaller,phase,Nat.sub_lt_sub_right above smaller,
    (B8ExactBalance.covers_iff path).2 smaller⟩

/-- A single upward pair (1,2) is repaid by the next short pure
connector. The return is in the same ternary phase and costs 527. -/
theorem one_two_short {N U V Q j S B : Nat} (large : 32≤N) (high : High N U)
    (origin : Segment N U j S B) (pair : Segment U V 2 3 5)
    (closing : Segment V Q 3 5 49) :
    Segment U Q 5 8 527 ∧ Segment N Q (j+5) (S+8) (243*B+2^S*527) ∧
      Q<U ∧ Q%27=26 ∧ B8ExactBalance.covers U 5 8 527 ∧
      (6*N≤Q → Hop N U Q ∧ Q-N<U-N) := by
  have tail : Segment U Q 5 8 527 := compose pair closing
  have equation : 256*Q=243*U+527 := tail.book
  have closeBook : 32*Q=27*V+49 := closing.book
  obtain ⟨lo,hi⟩ := high.1
  have above : N≤Q := by omega
  obtain ⟨smaller,phase,reduced,paid⟩ := mixed_rank large high tail
    (by omega) (by omega) above
  exact ⟨tail,compose origin tail,smaller,phase,paid,
    fun ge => ⟨⟨high,⟨⟨ge,by omega⟩,phase⟩,Or.inr (Or.inr (Or.inl tail))⟩,reduced⟩⟩

/-- The other order, (2,1), pays its excursion when the next pure
connector is short. Both clocks are still measured from the same N. -/
theorem two_one_short {N U V Q j S B : Nat} (large : 32≤N) (high : High N U)
    (origin : Segment N U j S B) (pair : Segment U V 2 3 7)
    (closing : Segment V Q 3 5 49) :
    Segment U Q 5 8 581 ∧ Segment N Q (j+5) (S+8) (243*B+2^S*581) ∧
      Q<U ∧ Q%27=26 ∧ B8ExactBalance.covers U 5 8 581 ∧
      (6*N≤Q → Hop N U Q ∧ Q-N<U-N) := by
  have tail : Segment U Q 5 8 581 := compose pair closing
  have equation : 256*Q=243*U+581 := tail.book
  have closeBook : 32*Q=27*V+49 := closing.book
  obtain ⟨lo,hi⟩ := high.1
  have above : N≤Q := by omega
  obtain ⟨smaller,phase,reduced,paid⟩ := mixed_rank large high tail
    (by omega) (by omega) above
  exact ⟨tail,compose origin tail,smaller,phase,paid,
    fun ge => ⟨⟨high,⟨⟨ge,by omega⟩,phase⟩,Or.inr (Or.inr (Or.inr tail))⟩,reduced⟩⟩

/-- The immediate three after (2,1) already lands in B8 below the
input pivot. The pair endpoint can exceed nine N. -/
theorem two_one_three {N U V Q j S B : Nat} (high : Band N U)
    (origin : Segment N U j S B) (pair : Segment U V 2 3 7)
    (third : Segment V Q 1 3 1) :
    Segment U Q 3 6 29 ∧ Segment N Q (j+3) (S+6) (27*B+2^S*29) ∧
      Front4bB8Debt.Admitted N Q ∧ Q<4*N ∧ Q-N<U-N ∧
      B8ExactBalance.covers U 3 6 29 := by
  obtain ⟨lo,hi⟩ := high
  have tail : Segment U Q 3 6 29 := compose pair third
  have book : 64*Q=27*U+29 := tail.book
  have pairBook : 8*V=9*U+7 := pair.book
  have cutBook : 8*Q=3*V+1 := third.book
  have phaseV : V%3=2 := by omega
  have phaseQ : Q%9=2 := by omega
  have above : N≤Q := by omega
  have width : Q<4*N := by omega
  have smaller : Q<U := by omega
  exact ⟨tail,compose origin tail,⟨above,by omega,(bits third (by decide)).2,phaseQ⟩,
    width,Nat.sub_lt_sub_right above smaller,(B8ExactBalance.covers_iff tail).2 smaller⟩

/-- Moving the cut backwards also pays a short pure connector followed
by (2,1), even though (2,1) in isolation expands. -/
theorem short_then_two_one {N P U Q j S B : Nat} (high : Band N P)
    (origin : Segment N P j S B) (closing : Segment P U 3 5 49)
    (pair : Segment U Q 2 3 7) :
    Segment P Q 5 8 665 ∧ Segment N Q (j+5) (S+8) (243*B+2^S*665) ∧
      Q<P ∧ Q%27=20 ∧ Q-N<P-N ∧ B8ExactBalance.covers P 5 8 665 ∧
      (Q<8*N → Front4bB8Debt.Admitted N Q) := by
  have tail : Segment P Q 5 8 665 := compose closing pair
  have book : 256*Q=243*P+665 := tail.book
  obtain ⟨lo,hi⟩ := high
  have smaller : Q<P := by omega
  have above : N≤Q := by omega
  have phase : Q%27=20 := by omega
  have odd := (bits pair (by decide)).2
  exact ⟨tail,compose origin tail,smaller,phase,Nat.sub_lt_sub_right above smaller,
    (B8ExactBalance.covers_iff tail).2 smaller,
    fun width => ⟨above,width,odd,by omega⟩⟩

/-- In the phase-26 band, neither mixed incoming word competes with one
of the pure words or with the other mixed word. -/
theorem predecessor_unique {N U V Q : Nat} (left : Hop N U Q) (right : Hop N V Q) :
    U=V := by
  obtain ⟨⟨⟨ulo,uhi⟩,uphase⟩,_,left⟩ := left
  obtain ⟨⟨⟨vlo,vhi⟩,vphase⟩,_,right⟩ := right
  rcases left with f|f|f|f <;> rcases right with g|g|g|g <;>
    have h := f.book <;> have j := g.book <;>
    simp only [Nat.reducePow] at h j <;> omega

end CollatzCharacterBridge.Q81RechargeHighTwo
