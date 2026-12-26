import ShadowOrientedRegionLexRows
namespace ShadowOrientedLexTiedDrop
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionLexMinimum
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem fullScore (j : Nat) :
    ShadowOrientedPrice43NarrowDual.score (9*j+6) true=108*j+80 := by
  have E : (9*j+6)%3≠2 := by omega
  simp [ShadowOrientedPrice43NarrowDual.score,X,E]
  omega

/-- All reverse minima a=9j+6 admit the same exact tie, at a smaller index.
The nonconvergent original X(a)=Y(j), so payF safely gives ¬C(X(j)). -/
theorem tiedDrop (j : Nat) (LM : LMin (9*j+6) true) : ¬Converges (X j) := by
  intro hx
  have U:=upper j false
  change ShadowOrientedPrice43NarrowDual.score j false≤4*Y j at U
  have P : lower (9*j+6) true j false := by
    unfold lower
    rw [fullScore]
    unfold Y at U
    omega
  have Yx : Y j=X (9*j+6) := by unfold X Y; omega
  have hy:=ShadowOrientedRegionLexMinimum.payF LM P hx
  rw [Yx] at hy
  exact LM.1.1.2 hy

structure Row where
  j : Prog
  terminal : Prog
  path : List Edge

def valid (s : Row) : Bool :=
  decide (0<s.terminal.a ∧ 68*(s.terminal.a+1)≤108*s.j.a+80 ∧
    68*s.terminal.d≤108*s.j.d) &&
  ShadowOrientedExternalChecker.pathOK ⟨0,0⟩ true (xp s.j) s.terminal s.path

theorem excludeRow (s : Row) (ok : valid s=true) (t : Nat) :
    ¬LMin (9*s.j.at t+6) true := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have I : State (xp s.j) true t := by
    change ¬Converges ((xp s.j).at t)
    rw [xp_at]
    exact tiedDrop _ LM
  have T:=ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM.1 (by simp [Prog.at]) I
  have P : 68*(s.terminal.at t+1)≤ShadowOrientedPrice43NarrowDual.score (9*s.j.at t+6) true := by
    rw [fullScore]
    have L := Nat.mul_le_mul_right t ok.1.2.2
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc]
    omega
  have pos : 0<s.terminal.at t := by unfold Prog.at; omega
  exact T (ShadowOrientedRegion68V2.region LM.1 pos P)
end ShadowOrientedLexTiedDrop
