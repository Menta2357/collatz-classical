import CrossWidths

namespace CrossUnion
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)
open Salida545875 (Pending Restricted a)
open Entrance1107 (Added Power)

def Extra (i : Nat) : Prop :=
  Union1107Wide68.Extra i ∨ (∃ t, i=CrossWidths.ind 4 t) ∨ ∃ t, i=CrossWidths.ind 7 t

def Rest : Prop := ∀ i, Pending i → ¬Added i →
  (¬∃ t, i=a t ∧ Power t) → ¬Extra i → Transfer i

theorem iff_remaining :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Rest := by
  refine ⟨fun h i hp _ _ _ => Salida545875.scope.mp h i hp, ?_⟩
  intro ext
  apply Salida545875.scope.mpr
  have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Pending i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih i hR hp
    have ind : Restricted i := by
      intro j jp jd
      have low : newRank j<n := by unfold NewDown at jd; omega
      exact ih _ low _ rfl jp
    by_cases h : Added i
    · exact Entrance1107.pay h ind
    by_cases p : ∃ t, i=a t ∧ Power t
    · obtain ⟨t,rfl,ht⟩ := p
      exact Salida545875.viaExit _ ind (fun _ => Entrance1107.powerEntry ht)
    by_cases e : Extra i
    · rcases e with ⟨t,rfl,g⟩|⟨t,rfl⟩|⟨t,rfl⟩
      · exact Entrada545875ExactFallback.finishWidened t g ind
      · exact CrossWidths.p4 t ind
      · exact CrossWidths.p7 t ind
    exact ext i hp h p e
  exact fun i hp => all _ _ rfl hp

theorem strict :
    Extra (CrossWidths.ind 4 0) ∧ Pending (CrossWidths.ind 4 0) ∧
      ¬Added (CrossWidths.ind 4 0) ∧
      (¬∃ t, CrossWidths.ind 4 0=a t ∧ Power t) ∧
      ¬Union1107Wide68.Extra (CrossWidths.ind 4 0) :=
  ⟨Or.inr (Or.inl ⟨0,rfl⟩), CrossWidths.strictWitness⟩

#print axioms iff_remaining
#print axioms strict
end CrossUnion
