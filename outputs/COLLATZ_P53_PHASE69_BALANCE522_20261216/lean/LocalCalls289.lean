import WeightBounds289
import Phase21
import P53Phase25

namespace SelectorAudit289
open CollatzCharacterBridge.CoberturaInverted
open P53Rank289 (rank)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- The two independently produced lists of phase-21 sources agree in order. -/
theorem sameRows : Phase21.newRows = P53Rank289.rows21 := rfl

theorem sameDomain (j : Nat) : Phase21.Allowed j ↔ P53Phase25.Allowed j :=
  and_assoc

private theorem omitWeight (i r w : Nat) (rest : List AutoRank.Sector)
    (miss : i % 2048 ≠ r) :
    AutoRank.wt (⟨2048,r,w⟩ :: rest) i = AutoRank.wt rest i := by
  change max (if decide (i%2048=r) = true then w else 1) (AutoRank.wt rest i) = _
  rw [if_neg (fun he => miss (of_decide_eq_true he))]
  exact Nat.max_eq_right (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) rest)

private theorem addWeight (i r w : Nat) (rest : List AutoRank.Sector) :
    AutoRank.wt (⟨2048,r,w⟩ :: rest) i =
      max (if decide (i%2048=r) = true then w else 1) (AutoRank.wt rest i) :=
  rfl

/-- Only use this identity on the origin 21 and permitted leaves.
    Row 341 to 25 prevents its use as a global equality of ranks. -/
theorem compatible (i : Nat) (n25 : i%2048≠25) (n341 : i%2048≠341) :
    rank i = Phase21.rank i := by
  unfold P53Rank289.rank Phase21.rank AutoRank.rank P53Rank289.weights Phase21.weights
  rw [omitWeight i 25 _ _ n25, addWeight i 21 _ _, omitWeight i 341 _ _ n341]
  rfl

/-- One local induction hypothesis, with the original a unchanged.
    No restoration, global induction or equivalence is used here. -/
theorem localCalls (a : Nat) (phase : a%2048=21 ∨ a%2048=25)
    (ih : ∀ j, P53Phase25.Allowed j → 4096*rank j < 729*rank a → Transfer j) :
    Transfer a := by
  rcases phase with p | p
  · apply Phase21.localTransfer a p
    intro j allowed h
    obtain ⟨old,n21,n25⟩ := (sameDomain j).mp allowed
    apply ih j ⟨old,n21,n25⟩
    rw [compatible j n25 old.1.2.1.2.1,compatible a (by omega) (by omega)]
    exact h
  · exact P53Phase25.localTransfer a p ih

theorem fromPointwise (ext : ∀ j, Phase13.Allowed j → j%2048≠21 → j%2048≠25 → Transfer j)
    (a : Nat) (phase : a%2048=21 ∨ a%2048=25) : Transfer a :=
  localCalls a phase (fun j ok _ => ext j ok.1 ok.2.1 ok.2.2)

end SelectorAudit289
