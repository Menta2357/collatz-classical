import Q81GrowingOneDecision
import Q81GrowingTwoAfterTwo

namespace CollatzCharacterBridge.Q81GrowingWeak

open StagedCylinder (Segment)
open Q81PureHighThree (Hop)
open Q81RechargeActivation (WeakEdge)

/-- The immediate expanding (2,1,1) and the two exact frontiers of
the second dose bank. A numerical fall outside B8 keeps its tag. -/
def TwoResidual (N H j S B : Nat) : Prop :=
  (∃ V Q, Segment H V 2 3 7 ∧ Segment V Q 1 1 1 ∧
    Segment N Q (j+3) (S+4) (27*B+2^S*29) ∧ 10*N<Q ∧ Q%27=17) ∨
  (∃ T, Segment H T 3 5 29 ∧ Q81GrowingTwoAfterTwo.Residual N H T j S B)

private theorem next_two {N H U j S B : Nat} (large : 32≤N)
    (high : Q81RechargeHighTwo.High N H) (origin : Segment N H j S B)
    (edge : Segment H U 1 2 1) :
    Q81GrowingTwo.Settled N H j S B ∨ TwoResidual N H j S B := by
  rcases Q81GrowingTwo.consume_first_two large high origin edge with
    done|⟨V,Q,b,live,below,pair,last,connector,full,_,_,_,many,_⟩
  · exact Or.inl done
  by_cases one : b=1
  · subst b
    have bank : Segment N Q (j+3) (S+4) (27*B+2^S*29) := full
    exact Or.inr (Or.inl ⟨V,Q,pair,last,bank,(many rfl).1,(many rfl).2⟩)
  have two : b=2 := by omega
  rw [two] at connector
  rcases Q81GrowingTwoAfterTwo.consume_second_bank large high origin connector with done|other
  · exact Or.inl done
  · exact Or.inr (Or.inr ⟨Q,connector,other⟩)

/-- Dispatch the actual weak edge produced by the previous pure-hop
decision. The two guards refer to the same fixed N and high checkpoint.
The remaining physical families carry their absolute books. -/
theorem decide_weak {N P H jP SP BP j S B : Nat} (large : 32≤N)
    (fromP : Segment N P jP SP BP) (prev : Hop N P H)
    (fromH : Segment N H j S B) (weak : WeakEdge N H j S B) :
    (Q81RechargeDoseClosure.Settled N H ∨ Q81GrowingTwo.Settled N H j S B) ∨
    (Q81GrowingOneDecision.Direct N P H j S B ∨
     Q81GrowingOneDecision.ShortBank N H j S B ∨
     TwoResidual N H j S B) := by
  obtain ⟨a,choice,edge,_⟩ := weak
  rcases choice with one|two
  · rw [one] at edge
    rcases Q81GrowingOneDecision.after_actual_one large fromP prev fromH edge with done|direct|bank
    · exact Or.inl (Or.inl done)
    · exact Or.inr (Or.inl direct)
    · exact Or.inr (Or.inr (Or.inl bank))
  rw [two] at edge
  have high : Q81RechargeHighTwo.High N H :=
    ⟨prev.2.1,Q81PureHighThree.residue prev⟩
  rcases next_two large high fromH edge with done|pair
  · exact Or.inl (Or.inr done)
  · exact Or.inr (Or.inr (Or.inr pair))

end CollatzCharacterBridge.Q81GrowingWeak
