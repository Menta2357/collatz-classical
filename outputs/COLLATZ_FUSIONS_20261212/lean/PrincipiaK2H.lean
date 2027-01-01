import Base65K2Adaptive

namespace PrincipiaK2H

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0PhaseTwoMinimum Base0Base65Minimum Base65K2 Base65K2Adaptive

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

def s (h : Nat) : Nat := 30207321+2^25*h
def t (h : Nat) : Nat := 16+65536*s h
def terminal (h : Nat) : Nat :=
  10944917891481915314+12157665459056928801*h

theorem excludes_s_zero (h : Nat) : 0<s h := by
  unfold s
  omega

theorem parameter_form (h : Nat) : t h=1979666989072+2^41*h := by
  unfold t s
  simp only [Nat.reducePow]
  omega

theorem origin_value (h : Nat) :
    Y (originalIndex (t h)) =
      30643940501150123034812+2^59*(3^10*h) := by
  rw [Base65K2.inputValue]
  rw [parameter_form]
  simp only [Nat.reducePow]
  omega

theorem source_value (h : Nat) :
    Y (sourceIndex (t h)) =
      27610687906683557359052+2^43*(3^20*h) := by
  rw [parameter_form]
  unfold Y sourceIndex
  simp only [Nat.reducePow]
  omega

theorem source_is_twice_cut_minus_one (h : Nat) :
    Y (sourceIndex (t h)) = 2*(cut (t h)-1) := by
  unfold Y sourceIndex cut
  omega

/-- Source labels have dyadic rank exactly one: the index plus two is 2 mod 8. -/
theorem source_rank_one (h : Nat) : (sourceIndex (t h)+2)%8=2 := by
  rw [parameter_form]
  unfold sourceIndex
  omega

theorem source_rank_and_price (h : Nat) :
    RankAtMostTwo (sourceIndex (t h)) ∧
      Y (sourceIndex (t h))<Y (originalIndex (t h)) :=
  Base65K2Adaptive.sourcePrice (t h)

theorem terminal_from_origin (h : Nat) :
    terminal h = 10944917891481915314+3^30*(3^10*h) := by
  unfold terminal
  simp only [Nat.reducePow]
  omega

theorem terminal_from_source (h : Nat) :
    terminal h = 10944917891481915314+3^20*(3^20*h) := by
  unfold terminal
  simp only [Nat.reducePow]
  omega

/-- The first endpoint is the actual 59-step path, with its original book. -/
theorem original_book (h : Nat) :
    Book (Y (originalIndex (t h))) (terminal h)
      59 30 745728279188574244 := by
  have base : Book 30643940501150123034812 10944917891481915314
      59 30 745728279188574244 := by
    unfold Book
    decide
  rw [origin_value, terminal_from_origin]
  exact Base65K2.liftBook base (3^10*h)

/-- The lower label follows its own 43-step book to the same endpoint. -/
theorem source_book (h : Nat) :
    Book (Y (sourceIndex (t h))) (terminal h)
      43 20 11367307545460 := by
  have base : Book 27610687906683557359052 10944917891481915314
      43 20 11367307545460 := by
    unfold Book
    decide
  rw [source_value, terminal_from_source]
  exact Base65K2.liftBook base (3^20*h)

/-- The two books meet physically at the same terminal for every h. -/
theorem shared_books (h : Nat) :
    Book (Y (originalIndex (t h))) (terminal h) 59 30 745728279188574244 ∧
    Book (Y (sourceIndex (t h))) (terminal h) 43 20 11367307545460 :=
  ⟨original_book h, source_book h⟩

/-- Exclusion under the stated smaller-label induction hypothesis. -/
theorem convergence_under_smaller (h : Nat)
    (smaller : SmallerLabels (originalIndex (t h))) :
    Converges (Y (originalIndex (t h))) := by
  obtain ⟨rank,price⟩ := source_rank_and_price h
  exact Base0Base65Minimum.sharedReduction
    (original_book h) (source_book h) rank price smaller

end PrincipiaK2H
