import Base0Base65Minimum

namespace Base65Eighth

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0PhaseTwoMinimum Base0Base65Minimum RankOne65Descent TerrasClock

/-- The parameter of the original Base65 seed in the eighth class. -/
def eighth (k : Nat) : Nat := 2+8*k

private theorem liftBook {n z clock odd cost : Nat}
    (book : Book n z clock odd cost) (t : Nat) :
    Book (n+2^clock*t) (z+3^odd*t) clock odd cost := by
  obtain ⟨step,count,add⟩ := cylinder n clock t
  exact ⟨by simpa only [book.1,book.2.1] using step,
    count.trans book.2.1,add.trans book.2.2⟩

private theorem historicalThen (h : Nat) {z clock odd cost : Nat}
    (tail : Book (terminal h) z clock odd cost) :
    Book (Y (index h)) z (8+clock) (5+odd) (3^odd*908+2^8*cost) := by
  have original := historicalBook h
  refine ⟨?_,?_,?_⟩
  · rw [orbit_add,original.1,tail.1]
  · rw [oddCount_add,original.1,original.2.1,tail.2.1]
  · rw [additive_add,original.1,original.2.2,tail.2.1,tail.2.2]

theorem forwardEOOEOBook (t : Nat) :
    Book (Y (index (eighth (3+4*t)))) (Y (432302+531441*t))
      13 8 36292 := by
  have base : Book 13833686 11672174 5 3 46 := by unfold Book; decide
  have input : terminal (eighth (3+4*t)) = 13833686+2^5*(531441*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  have output : Y (432302+531441*t) = 11672174+3^3*(531441*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have tail : Book (terminal (eighth (3+4*t))) (Y (432302+531441*t))
      5 3 46 := by
    rw [input,output]
    exact liftBook base (531441*t)
  simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using historicalThen _ tail

theorem forwardEOOEO (t : Nat) (phase : t%8 ≠ 0)
    (smaller : SmallerLabels (index (eighth (3+4*t)))) :
    Converges (Y (index (eighth (3+4*t)))) := by
  refine forwardReduction (forwardEOOEOBook t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem forwardEOOOEEBook (t : Nat) :
    Book (Y (index (eighth (6+8*t)))) (Y (415441+531441*t))
      14 8 34244 := by
  have base : Book 26588270 11216927 6 3 38 := by unfold Book; decide
  have input : terminal (eighth (6+8*t)) = 26588270+2^6*(531441*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  have output : Y (415441+531441*t) = 11216927+3^3*(531441*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have tail : Book (terminal (eighth (6+8*t))) (Y (415441+531441*t))
      6 3 38 := by
    rw [input,output]
    exact liftBook base (531441*t)
  simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using historicalThen _ tail

theorem forwardEOOOEE (t : Nat) (phase : t%8 ≠ 5)
    (smaller : SmallerLabels (index (eighth (6+8*t)))) :
    Converges (Y (index (eighth (6+8*t)))) := by
  refine forwardReduction (forwardEOOOEEBook t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem forwardEOOOOEEBook (t : Nat) :
    Book (Y (index (eighth (12+16*t)))) (Y (1221033+1594323*t))
      15 9 106828 := by
  have base : Book 52097438 32967911 7 4 130 := by unfold Book; decide
  have input : terminal (eighth (12+16*t)) = 52097438+2^7*(531441*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  have output : Y (1221033+1594323*t) = 32967911+3^4*(531441*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have tail : Book (terminal (eighth (12+16*t))) (Y (1221033+1594323*t))
      7 4 130 := by
    rw [input,output]
    exact liftBook base (531441*t)
  simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using historicalThen _ tail

theorem forwardEOOOOEE (t : Nat) (phase : t%8 ≠ 7)
    (smaller : SmallerLabels (index (eighth (12+16*t)))) :
    Converges (Y (index (eighth (12+16*t)))) := by
  refine forwardReduction (forwardEOOOOEEBook t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem forwardAtOneBook (t : Nat) :
    Book (Y (index (eighth (1+262144*t)))) (Y (617+129140163*t))
      29 13 1064460556 := by
  have base : Book 5330630 16679 21 8 4134778 := by unfold Book; decide
  have input : terminal (eighth (1+262144*t)) = 5330630+2^21*(531441*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  have output : Y (617+129140163*t) = 16679+3^8*(531441*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have tail : Book (terminal (eighth (1+262144*t))) (Y (617+129140163*t))
      21 8 4134778 := by
    rw [input,output]
    exact liftBook base (531441*t)
  simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using historicalThen _ tail

theorem forwardAtOne (t : Nat) (phase : t%8 ≠ 7)
    (smaller : SmallerLabels (index (eighth (1+262144*t)))) :
    Converges (Y (index (eighth (1+262144*t)))) := by
  refine forwardReduction (forwardAtOneBook t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem source0mod9Book (t : Nat) :
    Book (Y (14785+524288*t)) (terminal (eighth (0+9*t))) 16 11 289067 := by
  have base : Book 399215 1079102 16 11 289067 := by unfold Book; decide
  have input : Y (14785+524288*t) = 399215+2^16*(216*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have output : terminal (eighth (0+9*t)) = 1079102+3^11*(216*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (216*t)

theorem source0mod9 (t : Nat)
    (smaller : SmallerLabels (index (eighth (0+9*t)))) :
    Converges (Y (index (eighth (0+9*t)))) := by
  refine sharedReduction (historicalBook _) (source0mod9Book t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem source5mod9Book (t : Nat) :
    Book (Y (612113+1048576*t)) (terminal (eighth (5+9*t))) 17 11 400987 := by
  have base : Book 16527071 22336742 17 11 400987 := by unfold Book; decide
  have input : Y (612113+1048576*t) = 16527071+2^17*(216*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have output : terminal (eighth (5+9*t)) = 22336742+3^11*(216*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (216*t)

theorem source5mod9 (t : Nat)
    (smaller : SmallerLabels (index (eighth (5+9*t)))) :
    Converges (Y (index (eighth (5+9*t)))) := by
  refine sharedReduction (historicalBook _) (source5mod9Book t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem source4mod27Book (t : Nat) :
    Book (Y (165201+1048576*t)) (terminal (eighth (4+27*t))) 17 12 755281 := by
  have base : Book 4460447 18085214 17 12 755281 := by unfold Book; decide
  have input : Y (165201+1048576*t) = 4460447+2^17*(216*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have output : terminal (eighth (4+27*t)) = 18085214+3^12*(216*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (216*t)

theorem source4mod27 (t : Nat)
    (smaller : SmallerLabels (index (eighth (4+27*t)))) :
    Converges (Y (index (eighth (4+27*t)))) := by
  refine sharedReduction (historicalBook _) (source4mod27Book t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem source25mod27Book (t : Nat) :
    Book (Y (1961521+2097152*t)) (terminal (eighth (25+27*t))) 18 12 979121 := by
  have base : Book 52961087 107367302 18 12 979121 := by unfold Book; decide
  have input : Y (1961521+2097152*t) = 52961087+2^18*(216*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have output : terminal (eighth (25+27*t)) = 107367302+3^12*(216*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (216*t)

theorem source25mod27 (t : Nat)
    (smaller : SmallerLabels (index (eighth (25+27*t)))) :
    Converges (Y (index (eighth (25+27*t)))) := by
  refine sharedReduction (historicalBook _) (source25mod27Book t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem source12mod27Book (t : Nat) :
    Book (Y (1903563+4194304*t)) (terminal (eighth (12+27*t))) 19 12 2489683 := by
  have base : Book 51396221 52097438 19 12 2489683 := by unfold Book; decide
  have input : Y (1903563+4194304*t) = 51396221+2^19*(216*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have output : terminal (eighth (12+27*t)) = 52097438+3^12*(216*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (216*t)

theorem source12mod27 (t : Nat)
    (smaller : SmallerLabels (index (eighth (12+27*t)))) :
    Converges (Y (index (eighth (12+27*t)))) := by
  refine sharedReduction (historicalBook _) (source12mod27Book t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

theorem source7mod27Book (t : Nat) :
    Book (Y (1126840+4194304*t)) (terminal (eighth (7+27*t))) 19 12 3021124 := by
  have base : Book 30424700 30839798 19 12 3021124 := by unfold Book; decide
  have input : Y (1126840+4194304*t) = 30424700+2^19*(216*t) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  have output : terminal (eighth (7+27*t)) = 30839798+3^12*(216*t) := by
    unfold terminal eighth
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (216*t)

theorem source7mod27 (t : Nat)
    (smaller : SmallerLabels (index (eighth (7+27*t)))) :
    Converges (Y (index (eighth (7+27*t)))) := by
  refine sharedReduction (historicalBook _) (source7mod27Book t) ?_ ?_ smaller
  · unfold RankAtMostTwo
    omega
  · unfold Y index eighth
    omega

end Base65Eighth
