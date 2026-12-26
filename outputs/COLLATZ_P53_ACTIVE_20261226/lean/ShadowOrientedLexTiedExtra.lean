import ShadowOrientedLexTiedDropRows
namespace ShadowOrientedLexTiedExtra
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionLexMinimum ShadowOrientedLexTiedDrop
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

def validExtra (s : Row) : Bool :=
  decide (0<s.terminal.a ∧ 68*(s.terminal.a+1)≤108*s.j.a+80 ∧
    68*s.terminal.d≤108*s.j.d) &&
  ShadowOrientedExternalChecker.pathOK (yp s.j) true (xp s.j) s.terminal s.path

/-- After the tied drop, ordinary strict paid edges use the original
scalar minimum; no new equal-score payments are smuggled in. -/
theorem excludeExtra (s : Row) (ok : validExtra s=true) (t : Nat) :
    ¬LMin (9*s.j.at t+6) true := by
  intro LM
  simp only [validExtra,Bool.and_eq_true,decide_eq_true_eq] at ok
  have I : State (xp s.j) true t := by
    change ¬Converges ((xp s.j).at t)
    rw [xp_at]
    exact tiedDrop _ LM
  have B : 4*(yp s.j).at t≤ShadowOrientedPrice43NarrowDual.score (9*s.j.at t+6) true := by
    rw [yp_at,fullScore]
    unfold Y
    omega
  have T:=ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM.1 B I
  have P : 68*(s.terminal.at t+1)≤ShadowOrientedPrice43NarrowDual.score (9*s.j.at t+6) true := by
    rw [fullScore]
    have L := Nat.mul_le_mul_right t ok.1.2.2
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc]
    omega
  have pos : 0<s.terminal.at t := by unfold Prog.at; omega
  exact T (ShadowOrientedRegion68V2.region LM.1 pos P)

end ShadowOrientedLexTiedExtra
