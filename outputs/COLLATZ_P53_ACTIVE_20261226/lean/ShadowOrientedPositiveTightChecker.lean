import ShadowOrientedExternalChecker
namespace ShadowOrientedPositiveTightChecker
open ShadowOrientedMinimum ShadowOrientedChecker ShadowOrientedExternalChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000

def tightBudget (v : Prog) (phase rev : Bool) : Prog :=
  if rev then if phase then ⟨4*v.a,4*v.d⟩ else ⟨5*v.a,5*v.d⟩
  else ⟨34*v.a,34*v.d⟩

theorem tightBudgetAt (v : Prog) (phase rev : Bool) (t : Nat) :
    (tightBudget v phase rev).at t=if rev then if phase then 4*v.at t else 5*v.at t else 34*v.at t := by
  cases phase <;> cases rev <;> simp [tightBudget,Prog.at,Nat.mul_add,Nat.mul_assoc]

def valid (phase rev : Bool) (c : Row) : Bool :=
  ShadowOrientedExternalChecker.pathOK (tightBudget c.v phase rev) rev (x c.v phase) c.terminal c.p &&
  ShadowOrientedExternalChecker.pathOK (tightBudget c.v phase rev) (!rev) (y c.v phase) c.terminal c.q

theorem sound (phase rev : Bool) (c : Row) (ok : ShadowOrientedPositiveTightChecker.valid phase rev c=true)
    {a : Nat} (t : Nat) (min : Minimal a rev)
    (bound : (tightBudget c.v phase rev).at t≤value a rev)
    (HX : Converges (X a) ↔ Converges ((x c.v phase).at t))
    (HY : Converges (Y a) ↔ Converges ((y c.v phase).at t)) : False := by
  simp only [ShadowOrientedPositiveTightChecker.valid,Bool.and_eq_true] at ok
  cases rev
  · have H : State (x c.v phase) false t := HX.mp min.1.1
    have B : State (y c.v phase) true t := fun g => min.1.2 (HY.mpr g)
    have G := ShadowOrientedExternalChecker.pathSound ok.1 t min bound H
    have K := ShadowOrientedExternalChecker.pathSound ok.2 t min bound B
    exact K G
  · have H : State (x c.v phase) true t := fun g => min.1.2 (HX.mpr g)
    have B : State (y c.v phase) false t := HY.mp min.1.1
    have K := ShadowOrientedExternalChecker.pathSound ok.1 t min bound H
    have G := ShadowOrientedExternalChecker.pathSound ok.2 t min bound B
    exact K G
end ShadowOrientedPositiveTightChecker
