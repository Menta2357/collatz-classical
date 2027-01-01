import ShadowOrientedFirstDiff15
namespace ShadowOrientedRank
open P53Balance CollatzCharacterBridge.CoberturaInverted ShadowOrientedMinimum
set_option maxHeartbeats 1500000

/-- Separate orientation-sensitive measure. The 523 historical range
    and weights themselves are unchanged. Do NOT equate this minimum
    with the minimum of the physical bad arm. -/
def factor (rev : Bool) : Nat := if rev then 729 else 4096
def rank (a : Nat) (rev : Bool) : Nat := factor rev * newRank a
def Minimum (a : Nat) (rev : Bool) : Prop :=
  Bad a rev ∧ ∀ b r, Bad b r → rank a rev≤rank b r

theorem hasMinimum (a : Nat) (r : Bool) (bad : Bad a r) :
    ∃ b s, Minimum b s := by
  classical
  have H (n : Nat) : ∀ x q, rank x q=n → Bad x q → ∃ b s, Minimum b s := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x q eq hx
      by_cases lower : ∃ b s, Bad b s ∧ rank b s<n
      · obtain ⟨b,s,hb,lt⟩ := lower
        exact ih (rank b s) lt b s rfl hb
      · refine ⟨x,q,hx,?_⟩
        intro b s hb
        apply Classical.byContradiction
        intro ht
        exact lower ⟨b,s,hb,by omega⟩
  exact H (rank a r) a r rfl bad

/-- Every historically priced ordinary transfer is strictly smaller
    in this oriented rank, for BOTH possible root orientations. -/
theorem rankDown {a j : Nat} {rev : Bool} (h : NewDown a j) :
    rank j false<rank a rev := by
  unfold NewDown at h
  cases rev <;> simp [rank,factor] <;> omega

theorem payForward {a r} (h : Minimum a r) {j : Nat} (lt : rank j false<rank a r) :
    Transfer j := by
  classical
  intro hx
  apply Classical.byContradiction
  intro bad
  have B : Bad j false := ⟨hx,bad⟩
  have v := h.2 j false B
  omega

theorem payReverse {a r} (h : Minimum a r) {j : Nat} (lt : rank j true<rank a r) :
    Converges (Y j) → Converges (X j) := by
  classical
  intro hy
  apply Classical.byContradiction
  intro bad
  have B : Bad j true := ⟨hy,bad⟩
  have v := h.2 j true B
  omega

theorem allLower {a r} (h : Minimum a r) : ∀ j, NewDown a j → Transfer j :=
  fun _ hj => payForward h (rankDown hj)

theorem get {a r} (h : Minimum a r) : Rest28Triple.Get a :=
  fun _ _ _ down => allLower h _ down

theorem excludesCompression {a : Nat} (add : CompressionDelta.Added a) :
    ¬Minimum a false := by
  intro h
  have P := CompressionDelta.paid a add (get h)
  have B : Converges (X a) ∧ ¬Converges (Y a) := h.1
  exact B.2 (P B.1)

theorem sufficient (exclude : ∀ a r, ¬Minimum a r) :
    ∀ n : Nat, 0<n → Converges n := by
  classical
  apply CompressionDelta.convergence_iff_remaining.mpr
  intro i _ _ hx
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,s,h⟩ := hasMinimum i false (show Bad i false from ⟨hx,bad⟩)
  exact exclude b s h
end ShadowOrientedRank
