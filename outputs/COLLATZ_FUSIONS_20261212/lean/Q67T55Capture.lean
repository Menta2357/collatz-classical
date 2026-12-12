import A2SecondOne
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Q67T55Capture

open A2SecondSwitchWordCompiler (ValWord compile_word)
open StagedCylinder (Segment offset shifted_segment_as)

def seed (t : Nat) : Nat := offset 147689623404908334263291007 88 0 t
private def beforeBreak (t : Nat) : Nat := offset 443995023295303029540886765 4 54 t
def terminal (t : Nat) : Nat := 166498133735738636077832537+2*3^55*t
def source (t : Nat) : Nat := 110998755823825757385221691+4*3^54*t

private def valuationWord : List Nat :=
  [1,1,1,1,1,1,2,2,1,1,2,3,3,1,2,1,1,1,1,2,1,2,1,1,5,1,2,
   2,1,1,1,1,2,3,2,1,2,1,1,2,1,2,1,1,3,2,1,1,1,1,2,3,1,2]

private theorem basePrefix :
    Segment 147689623404908334263291007 443995023295303029540886765
      54 84 341645810943625375975660057 :=
  compile_word valuationWord (by decide) (by decide) (by decide) (by decide)
    (by intro a member; simp [valuationWord] at member; omega) (by decide)

private theorem history (t : Nat) :
    Segment (seed t) (beforeBreak t) 54 84 341645810943625375975660057 :=
  shifted_segment_as basePrefix 3 0 t 88 0 4 54 (by decide) rfl rfl rfl

private theorem height (t : Nat) : beforeBreak t<4*seed t+1 := by
  have slope := Nat.mul_le_mul_right t (by decide : 2^4*3^54≤4*(2^88*3^0))
  simp only [seed,beforeBreak,offset,Nat.mul_add,← Nat.mul_assoc]
  omega

private theorem source_eq (t : Nat) : source t=(beforeBreak t-1)/4 := by
  have book : beforeBreak t=4*source t+1 := by
    simp only [beforeBreak,source,offset,Nat.mul_add,← Nat.mul_assoc]
    omega
  omega

private theorem lastBook (t : Nat) : 3*beforeBreak t+1=2^3*terminal t := by
  simp only [beforeBreak,terminal,offset,Nat.mul_add,← Nat.mul_assoc]
  omega

private theorem lastStep (t : Nat) : step (beforeBreak t)=terminal t := by
  have positiveX : 0<beforeBreak t := by unfold beforeBreak offset; omega
  have oddX : beforeBreak t%2=1 :=
    (StagedCylinder.offset_mod_power _ _ _ _ 1 (by decide)).trans (by decide)
  have positiveZ : 0<terminal t := by unfold terminal; omega
  have oddZ : terminal t%2=1 := by
    simpa [terminal,offset,Nat.pow_one] using
      (StagedCylinder.offset_mod_power 166498133735738636077832537 1 55 t 1
        (by decide)).trans (by decide : 166498133735738636077832537 % 2^1=1)
  exact A2Header.physical_endpoint
    (A2Header.Physical.edge positiveX oddX positiveZ oddZ (by decide) (lastBook t))

/-- Every seed in the cylinder meets a smaller positive odd source at
    the 55th original return and the first auxiliary return. -/
theorem capture (t : Nat) :
    0<source t ∧ source t%2=1 ∧ source t<seed t ∧
      Segment (seed t) (terminal t) 55 87 1044280245944710194722278987 ∧
      Segment (source t) (terminal t) 1 1 1 ∧
      orbit (seed t) 55=orbit (source t) 1 := by
  have factor : 3*beforeBreak t+1=2^3*step (beforeBreak t) := by
    rw [lastStep t]
    exact lastBook t
  have meeting := A2SecondOne.quarter_capture (history t) (height t)
    (by decide : 3≤3) factor
  simpa only [← source_eq t,lastStep t,show 54+1=55 by decide,
    show 84+3=87 by decide,show 3-2=1 by decide,
    show 3*341645810943625375975660057+2^84=1044280245944710194722278987 by decide]
    using meeting

theorem converges_under_IH (t : Nat)
    (ih : ∀ w : Nat, 0<w → w%2=1 → w<seed t → ∃ j, orbit w j=1) :
    ∃ j, orbit (seed t) j=1 := by
  apply A2SecondOne.quarter_closes_under_IH (history t) (height t) (by decide : 3≤3)
  · rw [lastStep t]
    exact lastBook t
  · exact ih

end CollatzCharacterBridge.Q67T55Capture
