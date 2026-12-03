import Front4bAfterTwoStrong
import Front4bAfterExpansiveThree

namespace CollatzCharacterBridge.Front4bAfterTwoFive

open StagedCylinder (Segment compose offset shifted_segment_as)
open A2SecondSwitchWordCompiler (compile_word ValWord)

def seed (t : Nat) := offset 66464320012335743027409427361337040186417353958215 152 1 t
def landing (t : Nat) := offset 739911148315471075331559099340773497328966061017977 16 89 t
def bankEnd (t : Nat) := offset 936450047086768079716504485103166457556972670975879 10 93 t
def weakEnd (t : Nat) := offset 1580259454458921134521601318611593397127391382271797 6 96 t
def terminal (t : Nat) := offset 148149323855523856361400123619836880980692942087981 1 97 t

private theorem prefixHistory (t : Nat) : Segment (seed t) (landing t) 88 136
    5142042067445424127819835797926184243522457 := by
  have hist := (Front4bAfterExpansiveThree.commonHistory (18944+2^15*t)).2.2.2
  have ns : Front4bAfterExpansiveThree.seedCommon (18944+2^15*t)=seed t := by
    change 66454418481467595430734585502423984313908698653511+2^137*3^1*(18944+2^15*t)=seed t
    simp only [seed,offset,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc,
      Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
  have ys : Front4bAfterExpansiveThree.landingCommon (18944+2^15*t)=landing t := by
    change 739800919954248506248761708251539359247146230878073+2^1*3^89*(18944+2^15*t)=landing t
    simp only [landing,offset,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc,
      Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
  simpa only [ns,ys] using hist

private theorem bank (t : Nat) : Segment (landing t) (bankEnd t) 4 6 119 := by
  have base : Segment 739911148315471075331559099340773497328966061017977
      936450047086768079716504485103166457556972670975879 4 6 119 :=
    compile_word [2,1,2,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact shifted_segment_as base 9 89 t 16 89 10 93 (by decide) rfl rfl (by decide)

private theorem weak (t : Nat) : Segment (bankEnd t) (weakEnd t) 3 4 19 := by
  have base : Segment 936450047086768079716504485103166457556972670975879
      1580259454458921134521601318611593397127391382271797 3 4 19 :=
    compile_word [1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact shifted_segment_as base 5 93 t 10 93 6 96 (by decide) rfl rfl (by decide)

private theorem five (t : Nat) : Segment (weakEnd t) (terminal t) 1 5 1 := by
  have base : Segment 1580259454458921134521601318611593397127391382271797
      148149323855523856361400123619836880980692942087981 1 5 1 :=
    compile_word [5] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact shifted_segment_as base 0 96 t 6 96 1 97 (by decide) rfl rfl (by decide)

/-- The weak two is followed by a five on an entire physical family.
The common terminal remains above the A2 window. -/
theorem capture (t : Nat) :
    let w := (weakEnd t-13)/24
    2*seed t+1<terminal t ∧ 0<w ∧ w%2=1 ∧ w<seed t ∧
      Segment (seed t) (terminal t) 96 151 34983601928478848592385777295974439749532425273 ∧
      Segment w (terminal t) 2 2 5 ∧ A2CertifiedLanding.PaidMeeting (seed t) := by
  have budget : weakEnd t<24*seed t+13 := by
    simp only [weakEnd,seed,offset,Nat.reducePow,Nat.reduceMul]
    omega
  have above : 2*seed t+1<terminal t := by
    simp only [seed,terminal,offset,Nat.reducePow,Nat.reduceMul]
    omega
  have history : Segment (seed t) (bankEnd t) 92 142
      426871769488958823704354943672822310519114601 :=
    compose (prefixHistory t) (bank t)
  obtain ⟨wp,wo,wl,orig,source,paid⟩ :=
    Front4bR78.captureAtFive history (weak t) (five t) budget
  exact ⟨above,wp,wo,wl,orig,source,paid⟩

end CollatzCharacterBridge.Front4bAfterTwoFive
