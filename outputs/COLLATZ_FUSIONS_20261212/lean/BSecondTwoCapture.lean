import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.BSecondTwoCapture

open A2SecondSwitchWordCompiler (ValWord compile_word)
open StagedCylinder (Segment compose offset shifted_segment_as)

private def seedBase : Nat := 1085549994966642508707761038860383617710832380463
private def sourceBase : Nat := 730516417933981049662363481819203780241141006335
private def terminalBase : Nat := 2060848818569485387624890097211509524247908347287
private def sourceRupture : Nat :=
  131999828926243005286032007337119563590631863766291786496124212565

def seed (t : Nat) : Nat := offset seedBase 8 95 t
def source (t : Nat) : Nat := offset sourceBase 158 0 t
def terminal (t : Nat) : Nat := offset terminalBase 1 100 t

private theorem baseOriginal : Segment seedBase terminalBase 5 7 227 :=
  compile_word [1,1,1,2,2] (by decide) (by decide) (by decide) (by decide)
    (by intro a member; simp [ValWord] at member; omega) (by decide)

private theorem baseSourceRun :
    Segment sourceBase sourceRupture 98 98 (3^98-2^98) := by
  let q : Nat := 1152551685460422547
  have start : 2^(98+1)*q-1=sourceBase := by decide
  have stop : 2*3^98*q-1=sourceRupture := by decide
  obtain ⟨endpoint,run⟩ := FixedSourceRun.ones_prefix 98 q (by decide : 0<q)
  rw [start,stop] at endpoint
  rw [start] at run
  simpa only [endpoint] using
    A2HalfAdaptive.ones_segment sourceBase 98 (by decide) (by decide) run

private theorem baseSource :
    Segment sourceBase terminalBase 100 157 526795502273659008183451517178873131548114686929 := by
  have final : Segment sourceRupture terminalBase 2 59 (3+2^55) :=
    compile_word [55,4] (by decide) (by decide) (by decide) (by decide)
      (by intro a member; simp [ValWord] at member; omega) (by decide)
  exact compose baseSourceRun final

private theorem sourceData (t : Nat) : 0<source t ∧ source t%2=1 ∧ source t<seed t := by
  have slope := Nat.mul_le_mul_right t (by decide : 2^158*3^0≤2^8*3^95)
  simp only [source, seed, sourceBase, seedBase, offset, Nat.reducePow, Nat.reduceMul] at slope ⊢
  omega

private theorem terminalHeight (t : Nat) : seed t<terminal t := by
  have slope := Nat.mul_le_mul_right t (by decide : 2^8*3^95≤2^1*3^100)
  simp only [seed, terminal, seedBase, terminalBase, offset, Nat.reducePow, Nat.reduceMul] at slope ⊢
  omega

/-- Both valuation words survive a common dyadic lift. The two
histories retain their separate clocks and additives. -/
theorem capture (t : Nat) :
    0<source t ∧ source t%2=1 ∧ source t<seed t ∧ seed t<terminal t ∧
      Segment (seed t) (terminal t) 5 7 227 ∧
      Segment (source t) (terminal t) 100 157 526795502273659008183451517178873131548114686929 ∧
      orbit (seed t) 5=orbit (source t) 100 := by
  obtain ⟨positive,odd,small⟩ := sourceData t
  have original : Segment (seed t) (terminal t) 5 7 227 :=
    shifted_segment_as baseOriginal 0 95 t 8 95 1 100 (by decide) rfl rfl (by decide)
  have auxiliary :
      Segment (source t) (terminal t) 100 157 526795502273659008183451517178873131548114686929 :=
    shifted_segment_as baseSource 0 0 t 158 0 1 100 (by decide) rfl rfl (by decide)
  exact ⟨positive,odd,small,terminalHeight t,original,auxiliary,
    (A2Header.physical_endpoint original.physical).trans
      (A2Header.physical_endpoint auxiliary.physical).symm⟩

/-- A paid meeting compares the auxiliary start with the original seed. -/
theorem paidMeeting (t : Nat) : A2CertifiedLanding.PaidMeeting (seed t) := by
  obtain ⟨positive,odd,small,_,original,auxiliary,_⟩ := capture t
  have terminalPositive : 0<terminal t := by unfold terminal terminalBase offset; omega
  have terminalOdd : terminal t%2=1 := by
    simp only [terminal, terminalBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  exact ⟨source t,terminal t,5,7,227,100,157,526795502273659008183451517178873131548114686929,
    positive,odd,small,terminalPositive,terminalOdd,original,auxiliary⟩

end CollatzCharacterBridge.BSecondTwoCapture
