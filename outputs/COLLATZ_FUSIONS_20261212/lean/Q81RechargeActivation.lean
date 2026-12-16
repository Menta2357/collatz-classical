import Q81RechargeThreeDecision

namespace CollatzCharacterBridge.Q81RechargeActivation

open StagedCylinder (Segment compose)
open Q81PureHighThree (Hop)
open Q81RechargeDoseClosure (Settled)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

/-- An actual valuation 1 or 2 is left at its exact high checkpoint.
The ledger from N is carried through that first weak edge. -/
def WeakEdge (N Z j S B : Nat) : Prop :=
  ∃ a, (a=1 ∨ a=2) ∧ Segment Z (step Z) 1 a 1 ∧
    Segment N (step Z) (j+1) (S+a) (3*B+2^S)

/-- Complete the valuation-three decision without an unbounded pure
continuation. A next pure hop can leave only an actual weak edge. -/
theorem first_three_activates {N P H V jP SP BP jH SH BH : Nat} (large : 32≤N)
    (fromP : Segment N P jP SP BP) (prev : Hop N P H)
    (fromH : Segment N H jH SH BH) (first : Segment H V 1 3 1) :
    Settled N H ∨ ∃ Z, Hop N H Z ∧ Z%27=26 ∧
      (WeakEdge N Z (jH+3) (SH+5) (27*BH+2^SH*49) ∨
       WeakEdge N Z (jH+4) (SH+6) (81*BH+2^SH*179)) := by
  rcases Q81RechargeThreeDecision.decide_after_three large fromP prev fromH first with
    done|⟨Z,hop,books⟩
  · exact Or.inl done
  have high := prev.2.1.1
  obtain ⟨floor,cap⟩ := hop.2.1
  have zp : 0<Z := by omega
  have zo : Z%2=1 := by
    rcases Q81PureHighThree.hop_book hop with h|h
    · have eq := A2Header.physical_endpoint h.physical
      exact eq ▸ step_odd _
    · have eq := A2Header.physical_endpoint h.physical
      exact eq ▸ step_odd _
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor Z zo
  have edge := P5R3S5.step_segment Z a zp zo live factor
  by_cases weak : a=1 ∨ a=2
  · refine Or.inr ⟨Z,hop,Q81PureHighThree.residue hop,?_⟩
    rcases books with left|right
    · exact Or.inl ⟨a,weak,edge,by
        simpa only [Nat.pow_one,Nat.mul_one] using compose left edge⟩
    · exact Or.inr ⟨a,weak,edge,by
        simpa only [Nat.pow_one,Nat.mul_one] using compose right edge⟩
  by_cases a3 : a=3
  · rw [a3] at edge
    exact Or.inl (Or.inl (Or.inr
      (Q81RechargeAfterThree.two_hops_then_three fromP prev hop edge)))
  have settle_strong {j S B : Nat} (book : Segment N Z j S B) :
      Settled N H := by
    by_cases strong : 5≤a
    · exact Or.inl (Or.inl (Q81OverflowStrong.at_least_five large cap book edge strong))
    have four : a=4 := by omega
    rw [four] at edge
    obtain ⟨whole,below,land⟩ := Q81OverflowStrong.four_window large cap book edge
    exact Or.inr ⟨_,_,_,_,whole,by omega,Or.inr land⟩
  exact Or.inl (books.elim settle_strong settle_strong)

/-- A high pivot can initially expand past 9N during these ones.
The completed short ones run and actual three still land in B8 below it. -/
theorem short_ones_then_three {N H W Q j S B r : Nat} (large : 32≤N)
    (band : Q81PureHighThree.Band N H) (origin : Segment N H j S B)
    (ones : Segment H W r r (3^r-2^r)) (last : Segment W Q 1 3 1)
    (short : r=1 ∨ r=2) :
    Segment N Q (j+(r+1)) (S+(r+3))
      (3^(r+1)*B+2^S*(3*(3^r-2^r)+2^r)) ∧
    Front4bB8Debt.Admitted N Q ∧ Q-N<H-N := by
  have tail : Segment H Q (r+1) (r+3) (3*(3^r-2^r)+2^r) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose ones last
  obtain ⟨floor,cap⟩ := band
  have e := ones.book
  have l : 8*Q=3*W+1 := last.book
  have physical : Q%2=1 := (A2Header.physical_endpoint last.physical) ▸ step_odd _
  have settle : N≤Q ∧ Q<8*N ∧ Q<H ∧ Q%9=2 := by
    rcases short with eq|eq <;> rw [eq] at e <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one] at e <;> omega
  exact ⟨compose origin tail,⟨settle.1,settle.2.1,physical,settle.2.2.2⟩,
    Nat.sub_lt_sub_right settle.1 settle.2.2.1⟩

end CollatzCharacterBridge.Q81RechargeActivation
