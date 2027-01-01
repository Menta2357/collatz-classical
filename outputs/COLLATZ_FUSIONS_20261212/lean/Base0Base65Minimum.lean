import Base0PhaseTwoMinimum
import RankOne65Descent

namespace Base0Base65Minimum

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0PhaseTwoMinimum RankOne65Descent TerrasClock

/-- The inductive hypothesis at the original label, shared by both bases. -/
def SmallerLabels (u : Nat) : Prop :=
  ∀ v, RankAtMostTwo v → Y v < Y u → Converges (Y v)

def terminalIndex (h : Nat) : Nat := 600 + 19683*h

theorem terminalRank (h : Nat) :
    RankAtMostTwo (terminalIndex h) ↔ h%8 ≠ 2 := by
  unfold RankAtMostTwo terminalIndex
  omega

theorem forwardReduction {u v clock odd cost : Nat}
    (book : Book (Y u) (Y v) clock odd cost)
    (rank : RankAtMostTwo v) (price : Y v < Y u)
    (smaller : SmallerLabels u) : Converges (Y u) := by
  apply (converges_shift (Y u) clock).mp
  rw [book.1]
  exact smaller v rank price

theorem sharedReduction {u v z a b ox oy bx byy : Nat}
    (originalBook : Book (Y u) z a ox bx) (sourceBook : Book (Y v) z b oy byy)
    (rank : RankAtMostTwo v) (price : Y v < Y u)
    (smaller : SmallerLabels u) : Converges (Y u) := by
  have forward := (converges_shift (Y v) b).mpr (smaller v rank price)
  rw [sourceBook.1] at forward
  apply (converges_shift (Y u) a).mp
  rwa [originalBook.1]

theorem sevenClasses (h : Nat) (phase : h%8 ≠ 2) :
    Book (Y (index h)) (Y (terminalIndex h)) 8 5 908 ∧
      RankAtMostTwo (terminalIndex h) ∧ Y (terminalIndex h) < Y (index h) := by
  have terminalEq : Y (terminalIndex h) = terminal h := by
    unfold Y terminalIndex terminal
    omega
  rw [terminalEq]
  exact ⟨historicalBook h, (terminalRank h).mpr phase, (terminalPrice h).2.1⟩

theorem convergenceUnderCommonMinimum (u : Nat)
    (entry : (∃ s, u = phaseTwo s) ∨
      (∃ h, h%8 ≠ 2 ∧ u = index h))
    (smaller : SmallerLabels u) : Converges (Y u) := by
  rcases entry with ⟨s,rfl⟩ | ⟨h,phase,rfl⟩
  · exact convergenceUnderLabelMinimum s smaller
  · obtain ⟨book,rank,price⟩ := sevenClasses h phase
    exact forwardReduction book rank price smaller

end Base0Base65Minimum
