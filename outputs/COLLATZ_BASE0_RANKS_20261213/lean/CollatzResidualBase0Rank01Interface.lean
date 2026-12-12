import CollatzResidualBase0Rank2Partial

namespace CollatzResidualBase0Rank01Interface
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)

def Remaining0 : Prop := Base0Rank2Partial.Outside01

def Nonrecursive : Prop :=
  ∀ i, i%8=2 → (i+1)%3≠0 → (3*i+2)%8192≠0 → Transfer i

def ReturnY (b₀ : Nat) : Prop :=
  ∀ j, Converges (Y (b₀+384*j)) → Converges (Y (64*(b₀+384*j)+42))

theorem recursive_split {i : Nat} (ternary : (i+1)%3≠0)
    (divisible : (3*i+2)%8192=0) :
    (∃ j, i=64*(42+384*j)+42) ∨ (∃ j, i=64*(298+384*j)+42) := by
  by_cases first : i%24576=2730
  · exact Or.inl ⟨i/24576, by omega⟩
  · exact Or.inr ⟨i/24576, by omega⟩

theorem entry (b : Nat) : Path (X (64*b+42)) 6 (X b) 0 0 "EEEEEE" := by
  have book : Path 128 6 2 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (64*b+42) = 128+192*b by unfold X; omega,
      show X b = 2+3*b by unfold X; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) b

theorem transferRank2 (base : Nonrecursive) (ret42 : ReturnY 42) (ret298 : ReturnY 298)
    (i : Nat) (rank : i%8=2) (ternary : (i+1)%3≠0) : Transfer i := by
  induction i using Nat.strongRecOn with
  | ind a smaller =>
    by_cases cut : (3*a+2)%8192=0
    · rcases recursive_split ternary cut with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · intro hx
        have atX := (converges_shift _ 6).mpr hx
        rw [(entry (42+384*j)).1] at atX
        exact ret42 j (smaller (42+384*j) (by omega) (by omega) (by omega) atX)
      · intro hx
        have atX := (converges_shift _ 6).mpr hx
        rw [(entry (298+384*j)).1] at atX
        exact ret298 j (smaller (298+384*j) (by omega) (by omega) (by omega) atX)
    · exact base a rank ternary cut

theorem restore (rem : Remaining0) (base : Nonrecursive)
    (ret42 : ReturnY 42) (ret298 : ReturnY 298) :
    CollatzResidualBase0Rank2Partial.Remaining0 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh _
  by_cases phase : i%4=2
  · have ternary : (i+1)%3≠0 := by
      intro excluded
      exact eligible.1 ⟨(i+1)/3, by omega⟩
    exact transferRank2 base ret42 ret298 i (by omega) ternary
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh phase

theorem conditional_equivalence
    (base : Remaining0 → Nonrecursive)
    (ret42 : Remaining0 → ReturnY 42)
    (ret298 : Remaining0 → ReturnY 298) :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 := by
  apply CollatzResidualBase0Rank2Partial.convergence_iff_remaining.trans
  constructor
  · intro old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh _
    exact (CollatzResidualBase0Rank2Partial.restore old)
      i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh
  · intro rem
    exact restore rem (base rem) (ret42 rem) (ret298 rem)

end CollatzResidualBase0Rank01Interface
