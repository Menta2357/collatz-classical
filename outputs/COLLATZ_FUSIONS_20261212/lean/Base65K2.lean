import Base65Eighth

namespace Base65K2

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0PhaseTwoMinimum Base0Base65Minimum RankOne65Descent TerrasClock

/-- All statements retain the original label on the same Base65 progression. -/
def originalIndex (t : Nat) : Nat := index (Base65Eighth.eighth (2+3456*t))

/-- The rank and strict price are checked separately from the physical book. -/
def Reduction (t : Nat) : Prop :=
  ∃ v clock odd cost, Book (Y (originalIndex t)) (Y v) clock odd cost ∧
    RankAtMostTwo v ∧ Y v < Y (originalIndex t)

theorem convergenceOfReduction (t : Nat) (reduction : Reduction t)
    (smaller : SmallerLabels (originalIndex t)) : Converges (Y (originalIndex t)) := by
  obtain ⟨v,clock,odd,cost,book,rank,price⟩ := reduction
  exact forwardReduction book rank price smaller

theorem inputValue (t : Nat) : Y (originalIndex t) = 10094780+15479341056*t := by
  unfold originalIndex Y index Base65Eighth.eighth
  omega

/-- Lift a representative of the original orbit, preserving its full book. -/
theorem liftBook {n z clock odd cost : Nat}
    (book : Book n z clock odd cost) (t : Nat) :
    Book (n+2^clock*t) (z+3^odd*t) clock odd cost := by
  obtain ⟨step,count,add⟩ := cylinder n clock t
  exact ⟨by simpa only [book.1,book.2.1] using step,
    count.trans book.2.1,add.trans book.2.2⟩

/-- The suffix after the historical eight steps is `EOOOEOOEEOEO`. -/
theorem phase1of4Book (s : Nat) :
    Book (Y (originalIndex (1+4*s))) (Y (290754857+1162261467*s)) 20 12 4059908 := by
  have base : Book 15489435836 7850381159 20 12 4059908 := by unfold Book; decide
  have sourceEq : Y (originalIndex (1+4*s)) = 15489435836+2^20*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (290754857+1162261467*s) = 7850381159+3^12*(59049*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (59049*s)

theorem phase1of4 (s : Nat) (phase : s%8 ≠ 7) :
    Reduction (1+4*s) := by
  refine ⟨_,_,_,_,phase1of4Book s,?_,?_⟩
  · change (290754857+1162261467*s+2)%8 ≠ 0
    rw [show 290754857+1162261467*s+2=8*(36344357+145282683*s)+(3+3*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

/-- The suffix after the historical eight steps is `EOOOEOOEEOOEO`. -/
theorem phase2of8Book (s : Nat) :
    Book (Y (originalIndex (2+8*s))) (Y (871980336+3486784401*s)) 21 13 12441868 := by
  have base : Book 30968776892 23543469092 21 13 12441868 := by unfold Book; decide
  have sourceEq : Y (originalIndex (2+8*s)) = 30968776892+2^21*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (871980336+3486784401*s) = 23543469092+3^13*(59049*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (59049*s)

theorem phase2of8 (s : Nat) (phase : s%8 ≠ 6) :
    Reduction (2+8*s) := by
  refine ⟨_,_,_,_,phase2of8Book s,?_,?_⟩
  · change (871980336+3486784401*s+2)%8 ≠ 0
    rw [show 871980336+3486784401*s+2=8*(108997542+435848050*s)+(2+1*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

/-- The suffix after the historical eight steps is `EOOOEOOEEOOEE`. -/
theorem phase6of8Book (s : Nat) :
    Book (Y (originalIndex (6+8*s))) (Y (871790845+1162261467*s)) 21 12 3797764 := by
  have base : Book 92886141116 23538352835 21 12 3797764 := by unfold Book; decide
  have sourceEq : Y (originalIndex (6+8*s)) = 92886141116+2^21*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (871790845+1162261467*s) = 23538352835+3^12*(59049*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (59049*s)

theorem phase6of8 (s : Nat) (phase : s%8 ≠ 3) :
    Reduction (6+8*s) := by
  refine ⟨_,_,_,_,phase6of8Book s,?_,?_⟩
  · change (871790845+1162261467*s+2)%8 ≠ 0
    rw [show 871790845+1162261467*s+2=8*(108973855+145282683*s)+(7+3*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

/-- The suffix after the historical eight steps is `EOOOEOOEEOOOEE`. -/
theorem phase8of16Book (s : Nat) :
    Book (Y (originalIndex (8+16*s))) (Y (1743534318+3486784401*s)) 22 13 11917580 := by
  have base : Book 123844823228 47075426606 22 13 11917580 := by unfold Book; decide
  have sourceEq : Y (originalIndex (8+16*s)) = 123844823228+2^22*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (1743534318+3486784401*s) = 47075426606+3^13*(59049*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (59049*s)

theorem phase8of16 (s : Nat) (phase : s%8 ≠ 0) :
    Reduction (8+16*s) := by
  refine ⟨_,_,_,_,phase8of16Book s,?_,?_⟩
  · change (1743534318+3486784401*s+2)%8 ≠ 0
    rw [show 1743534318+3486784401*s+2=8*(217941790+435848050*s)+(0+1*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

/-- The suffix after the historical eight steps is `EOOOEOOEEOOOOEE`. -/
theorem phase4of32Book (s : Nat) :
    Book (Y (originalIndex (4+32*s))) (Y (1307757327+10460353203*s)) 23 14 36801316 := by
  have base : Book 61927459004 35309447849 23 14 36801316 := by unfold Book; decide
  have sourceEq : Y (originalIndex (4+32*s)) = 61927459004+2^23*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (1307757327+10460353203*s) = 35309447849+3^14*(59049*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (59049*s)

theorem phase4of32 (s : Nat) (phase : s%8 ≠ 5) :
    Reduction (4+32*s) := by
  refine ⟨_,_,_,_,phase4of32Book s,?_,?_⟩
  · change (1307757327+10460353203*s+2)%8 ≠ 0
    rw [show 1307757327+10460353203*s+2=8*(163469666+1307544150*s)+(1+3*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

/-- The suffix after the historical eight steps is `EOOOEOOEEOEEOEO`. -/
theorem phase3of32Book (s : Nat) :
    Book (Y (originalIndex (3+32*s))) (Y (326957096+3486784401*s)) 23 13 17946892 := by
  have base : Book 46448117948 8827841612 23 13 17946892 := by unfold Book; decide
  have sourceEq : Y (originalIndex (3+32*s)) = 46448117948+2^23*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (326957096+3486784401*s) = 8827841612+3^13*(59049*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (59049*s)

theorem phase3of32 (s : Nat) (phase : s%8 ≠ 6) :
    Reduction (3+32*s) := by
  refine ⟨_,_,_,_,phase3of32Book s,?_,?_⟩
  · change (326957096+3486784401*s+2)%8 ≠ 0
    rw [show 326957096+3486784401*s+2=8*(40869637+435848050*s)+(2+1*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

/-- The suffix after the historical eight steps is `EOOOEOOEEOOOEOEOEEOEEEEEEEEOOOEO`. -/
theorem zeroLiftBook (s : Nat) :
    Book (Y (originalIndex (33554432*s))) (Y (1185+61004779879896*s)) 40 20 2543327721860 := by
  have base : Book 10094780 32015 40 20 2543327721860 := by unfold Book; decide
  have sourceEq : Y (originalIndex (33554432*s)) = 10094780+2^40*(472392*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have targetEq : Y (1185+61004779879896*s) = 32015+3^20*(472392*s) := by
    unfold Y
    simp only [Nat.reducePow]
    omega
  rw [sourceEq,targetEq]
  exact liftBook base (472392*s)

theorem zeroLift (s : Nat) :
    Reduction (33554432*s) := by
  refine ⟨_,_,_,_,zeroLiftBook s,?_,?_⟩
  · change (1185+61004779879896*s+2)%8 ≠ 0
    rw [show 1185+61004779879896*s+2=8*(148+7625597484987*s)+(3+0*s) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y
    omega

end Base65K2
