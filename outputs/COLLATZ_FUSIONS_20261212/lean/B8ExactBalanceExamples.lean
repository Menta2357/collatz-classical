import B8ExactBalanceRecord
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.B8ExactBalanceExamples

open StagedCylinder (Segment compose)
open Front4bB8Debt (Admitted)
open A2SecondSwitchWordCompiler (ValWord compile_word cost total)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

def nexoSeed (t : Nat) : Nat := 349056536087101435+576460752303423488*t
private def afterFourPairs (t : Nat) : Nat := 559121077457879035+923378661099307008*t
private def afterEightPairs (t : Nat) : Nat := 895603854785435635+1479074071160291328*t
def nexoPivot (t : Nat) : Nat := 566749314356408489+935976560656121856*t
def nexoExpanded (t : Nat) : Nat := 637592978650959551+1052973630738137088*t
private def afterOnes (t : Nat) : Nat := 4841721681630724097+7996018508417728512*t
private def afterFiveTwos (t : Nat) : Nat := 1148963250621353473+1897492673384285184*t
def nexoLanding (t : Nat) : Nat := 545308730275368935+900567811781994726*t

private theorem affineResidue {x dx m r : Nat} (t : Nat) (base : x%m=r) (step : dx%m=0) :
    (x+dx*t)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod dx, step, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, base]

private theorem affineWord (word : List Nat) (t : Nat) {x dx y dy : Nat}
    (start : 0<x ∧ x%2=1 ∧ dx%2=0) (finish : 0<y ∧ y%2=1 ∧ dy%2=0)
    (valid : ValWord word)
    (offset : 2^total word*y=3^word.length*x+cost word)
    (slope : 2^total word*dy=3^word.length*dx) :
    Segment (x+dx*t) (y+dy*t) word.length (total word) (cost word) := by
  apply compile_word word (by omega) (affineResidue t start.2.1 start.2.2)
    (by omega) (affineResidue t finish.2.1 finish.2.2) valid
  calc
    _ = 2^total word*y+(2^total word*dy)*t := by rw [Nat.mul_add, Nat.mul_assoc]
    _ = (3^word.length*x+cost word)+(3^word.length*dx)*t := by rw [offset, slope]
    _ = _ := by simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl

private def fourPairs : List Nat := [1,2,1,2,1,2,1,2]

/-- The original history executes eight `(1,2)` pairs and then `(1,3,2,1)`.
    The grouped connector executes `(2,1)` and then `1^5,2^9,1`. -/
theorem nexoBooks (t : Nat) :
    Segment (nexoSeed t) (nexoPivot t) 20 31 13273172437 ∧
    Segment (nexoPivot t) (nexoExpanded t) 2 3 7 ∧
    Segment (nexoExpanded t) (nexoLanding t) 15 24 44124203 ∧
    Segment (nexoPivot t) (nexoLanding t) 17 27 453435973 ∧
    Segment (nexoSeed t) (nexoExpanded t) 22 34 134490937469 ∧
    Segment (nexoSeed t) (nexoLanding t) 37 58 2687845989473756735 := by
  have first : Segment (nexoSeed t) (afterFourPairs t) 8 12 12325 := by
    unfold nexoSeed afterFourPairs
    exact affineWord fourPairs t (by decide) (by decide) (by simp [ValWord, fourPairs]) (by decide) (by decide)
  have second : Segment (afterFourPairs t) (afterEightPairs t) 8 12 12325 := by
    unfold afterFourPairs afterEightPairs
    exact affineWord fourPairs t (by decide) (by decide) (by simp [ValWord, fourPairs]) (by decide) (by decide)
  have pivot : Segment (afterEightPairs t) (nexoPivot t) 4 7 157 := by
    unfold afterEightPairs nexoPivot
    exact affineWord [1,3,2,1] t (by decide) (by decide) (by simp [ValWord]) (by decide) (by decide)
  have expansion : Segment (nexoPivot t) (nexoExpanded t) 2 3 7 := by
    unfold nexoPivot nexoExpanded
    exact affineWord [2,1] t (by decide) (by decide) (by simp [ValWord]) (by decide) (by decide)
  have ones : Segment (nexoExpanded t) (afterOnes t) 5 5 211 := by
    unfold nexoExpanded afterOnes
    exact affineWord [1,1,1,1,1] t (by decide) (by decide) (by simp [ValWord]) (by decide) (by decide)
  have twos : Segment (afterOnes t) (afterFiveTwos t) 5 10 781 := by
    unfold afterOnes afterFiveTwos
    exact affineWord [2,2,2,2,2] t (by decide) (by decide) (by simp [ValWord]) (by decide) (by decide)
  have close : Segment (afterFiveTwos t) (nexoLanding t) 5 9 781 := by
    unfold afterFiveTwos nexoLanding
    exact affineWord [2,2,2,2,1] t (by decide) (by decide) (by simp [ValWord]) (by decide) (by decide)
  have origin : Segment (nexoSeed t) (nexoPivot t) 20 31 13273172437 :=
    compose (compose first second) pivot
  have renewal : Segment (nexoExpanded t) (nexoLanding t) 15 24 44124203 :=
    compose (compose ones twos) close
  exact ⟨origin, expansion, renewal, compose expansion renewal, compose origin expansion,
    compose (compose origin expansion) renewal⟩

/-- The announced three-decimal heights hold on the entire new family. -/
theorem nexoBands (t : Nat) :
    16235*nexoSeed t≤10000*nexoPivot t ∧ 10000*nexoPivot t<16245*nexoSeed t ∧
    18265*nexoSeed t≤10000*nexoExpanded t ∧ 10000*nexoExpanded t<18275*nexoSeed t ∧
    15615*nexoSeed t≤10000*nexoLanding t ∧ 10000*nexoLanding t<15625*nexoSeed t := by
  simp only [nexoSeed, nexoPivot, nexoExpanded, nexoLanding, Nat.mul_add, ←Nat.mul_assoc, Nat.reduceMul]
  omega

/-- Both endpoints of the grouped connector retain the B8 phase and
    the same original seed. The intermediate pivot strictly expands. -/
theorem nexoRanks (t : Nat) :
    Admitted (nexoSeed t) (nexoPivot t) ∧ Admitted (nexoSeed t) (nexoLanding t) ∧
    nexoLanding t<nexoPivot t ∧ nexoPivot t<nexoExpanded t ∧
    nexoExpanded t<2*nexoSeed t+1 ∧
    nexoLanding t-nexoSeed t<nexoPivot t-nexoSeed t := by
  obtain ⟨xLow, xHigh, yLow, yHigh, zLow, zHigh⟩ := nexoBands t
  have xOdd : nexoPivot t%2=1 := affineResidue t (by decide) (by decide)
  have xPhase : nexoPivot t%9=2 := affineResidue t (by decide) (by decide)
  have zOdd : nexoLanding t%2=1 := affineResidue t (by decide) (by decide)
  have zPhase : nexoLanding t%9=2 := affineResidue t (by decide) (by decide)
  exact ⟨⟨by omega, by omega, xOdd, xPhase⟩, ⟨by omega, by omega, zOdd, zPhase⟩,
    by omega, by omega, by omega, by omega⟩

/-- In the two-episode example, the second factor repays the expansion
and the complete connector passes the record test. -/
theorem nexoRecord (t : Nat) :
    B8ExactBalanceRecord.RecordTail 2 (nexoPivot t) (nexoLanding t) 17 27 453435973 ∧
      B8ExactBalance.covers (nexoPivot t) 17 27 453435973 := by
  have books := nexoBooks t
  have later : B8ExactBalanceRecord.RecordTail 1 (nexoExpanded t) (nexoLanding t)
      15 24 44124203 :=
    B8ExactBalanceRecord.RecordTail.prepend (r:=5) (q:=9)
      books.2.2.1 (.empty _) (by decide)
  have chain : B8ExactBalanceRecord.RecordTail 2 (nexoPivot t) (nexoLanding t)
      17 27 453435973 :=
    B8ExactBalanceRecord.RecordTail.prepend (r:=0) (q:=1) books.2.1 later (by decide)
  refine ⟨chain,(B8ExactBalanceRecord.record_repayment chain (by decide) ?_).2⟩
  have big : 159≤nexoPivot t := by simp only [nexoPivot]; omega
  omega

/-- The actual final valuation is three. The comparison with `4*198815`
    belongs to a scaled book, while the certified landing is `198815`. -/
theorem bThreeCounterexample :
    Admitted 147103 837803 ∧
    Segment 147103 837803 6 7 697 ∧
    Segment 837803 530173 4 7 101 ∧ Segment 530173 198815 1 3 1 ∧
    Segment 837803 198815 5 10 431 ∧ Segment 147103 198815 11 17 224539 ∧
    147103<198815 ∧ 198815<2*147103 ∧ 4*198815<837803 ∧
    256*(4*198815)=3^5*837803+431 := by
  have origin : Segment 147103 837803 6 7 697 :=
    compile_word [1,1,1,1,2,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have prefixBook : Segment 837803 530173 4 7 101 :=
    compile_word [1,2,2,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have last : Segment 530173 198815 1 3 1 :=
    compile_word [3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have tail : Segment 837803 198815 5 10 431 := compose prefixBook last
  exact ⟨by unfold Admitted; decide, origin, prefixBook, last, tail, compose origin tail,
    by decide, by decide, by decide, by decide⟩

theorem bThreeLanding : A2CertifiedLanding.Landing 147103 198815 := by
  obtain ⟨admit,origin,lead,last,_,_,_,_,_,_⟩ := bThreeCounterexample
  exact (B8ExactBalance.strong_exit (by decide) admit origin lead last (by decide)
    (by unfold B8ExactBalance.covers; decide)).2.2.2.2.1

end CollatzCharacterBridge.B8ExactBalanceExamples
