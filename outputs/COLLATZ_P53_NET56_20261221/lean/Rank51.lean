import Sector51

namespace Rank51
open P53Balance (newRank NewDown)
open R107Adaptive (rows523 checked523)

/-- Include all possible callbacks accepted by the new contract, even unused ones.
    The original table of 523 rows and its weight function are unchanged. -/
def Link (j i : Nat) := AutoRank.Edge rows523 j i ∨ (i%2048=51 ∧ Dual51.Leaf i j)

theorem contract {j i : Nat} (h : Link j i) : NewDown i j := by
  rcases h with h | ⟨_,_,_,_,pay⟩
  · exact AutoRank.contraction checked523 h
  · exact pay

theorem strict {j i : Nat} (h : Link j i) : newRank j < newRank i := by
  have hh := contract h
  unfold NewDown at hh
  omega

theorem wf : WellFounded Link :=
  Subrelation.wf (fun h => strict h) (measure newRank).wf

theorem noCycle (i : Nat) : ¬Relation.TransGen Link i i := by
  have chain : ∀ {a b}, Relation.TransGen Link a b → newRank a < newRank b := by
    intro a b h
    induction h with
    | single e => exact strict e
    | tail _ e ih => exact Nat.lt_trans ih (strict e)
  exact fun h => (Nat.lt_irrefl _) (chain h)
end Rank51
