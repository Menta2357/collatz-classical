import Base0Length32MinimalFailure
import Base0PhaseOneLabel

namespace Base0PhaseTwoMinimum

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0Length32MinimalFailure

/-- `u+2` is positive. Its dyadic rank is at most two exactly on this set. -/
def RankAtMostTwo (u : Nat) : Prop := (u+2)%8≠0

private theorem fromSharedTerminal {u v z a b ox oy bx byy : Nat}
    (originalBook : Book (Y u) z a ox bx) (sourceBook : Book (Y v) z b oy byy)
    (source : Converges (Y v)) : Converges (Y u) := by
  have forward := (converges_shift (Y v) b).mpr source
  rw [sourceBook.1] at forward
  apply (converges_shift (Y u) a).mp
  rwa [originalBook.1]

/-- Every `w = 124+192*t` with `t = 2 (mod 4)` is excluded as a minimum
nonconvergent label among labels of rank at most two. -/
theorem convergenceUnderLabelMinimum (s : Nat)
    (smaller : ∀ i, RankAtMostTwo i → Y i<Y (phaseTwo s) → Converges (Y i)) :
    Converges (Y (phaseTwo s)) := by
  let q := s/3
  rcases (show s=3*q ∨ s=1+3*q ∨ s=2+3*q by dsimp [q]; omega) with hz | ho | ht
  · rw [hz] at smaller ⊢
    obtain ⟨entry,source,_⟩ := phaseZeroBooks q
    have rank : RankAtMostTwo (1+8*q) := by unfold RankAtMostTwo; omega
    have price : Y (1+8*q)<Y (phaseTwo (3*q)) := by unfold Y phaseTwo; omega
    exact fromSharedTerminal entry source (smaller _ rank price)
  · have eq : phaseTwo s=Base0PhaseOneLabel.index q := by
      rw [ho]
      unfold phaseTwo Base0PhaseOneLabel.index
      omega
    rw [eq] at smaller ⊢
    apply Base0PhaseOneLabel.convergenceUnderRankOneMinimum
    intro i rank price
    exact smaller i (by unfold RankAtMostTwo; omega) price
  · rw [ht] at smaller ⊢
    obtain ⟨entry,source,_⟩ := phaseLastBooks q
    have rank : RankAtMostTwo (226+256*q) := by unfold RankAtMostTwo; omega
    have price : Y (226+256*q)<Y (phaseTwo (2+3*q)) := by unfold Y phaseTwo; omega
    exact fromSharedTerminal entry source (smaller _ rank price)

theorem transferUnderLabelMinimum (s : Nat)
    (smaller : ∀ i, RankAtMostTwo i → Y i<Y (phaseTwo s) → Converges (Y i)) :
    Transfer (phaseTwo s) := by
  intro _
  exact convergenceUnderLabelMinimum s smaller

end Base0PhaseTwoMinimum
