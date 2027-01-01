import ShadowOrientedLexTiedResidual16V2
namespace ShadowOrientedLexHighSourcesV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionLexMinimum ShadowOrientedLexTiedDrop
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

structure Row where
  w : Prog
  k : Nat
  terminal : Prog
  P : List Edge
  Q : List Edge

def badArmN (s : Row) : Prog := ⟨96*s.w.a-1,96*s.w.d⟩
def source (s : Row) : Prog := ⟨s.k*s.w.a-1,s.k*s.w.d⟩
def budget (s : Row) : Prog := ⟨864*s.w.a-7,864*s.w.d⟩

def valid (s : Row) : Bool :=
  decide (0<s.w.a ∧ 1<s.k ∧ 68*s.k*s.w.a≤3456*s.w.a-28 ∧ 68*s.k*s.w.d≤3456*s.w.d) &&
  ShadowOrientedExternalChecker.pathOK (budget s) true (badArmN s) s.terminal s.P &&
  ShadowOrientedExternalChecker.pathOK (budget s) false (source s) s.terminal s.Q

theorem excludeRow (s : Row) (ok : valid s=true) (t : Nat) :
    ¬LMin (9*(32*s.w.at t-1)+6) true := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨wp,kp,h0,h1⟩:=ok.1.1
  let w:=s.w.at t
  let j:=32*w-1
  have wpos : 0<w := by unfold w Prog.at; omega
  have B : ShadowOrientedPrice43NarrowDual.score (9*j+6) true=3456*w-28 := by
    rw [fullScore]
    unfold j
    omega
  have N : (badArmN s).at t=X j := by
    change 96*s.w.a-1+96*s.w.d*t=3*j+2
    simp only [j,w,Prog.at,Nat.mul_assoc]
    omega
  have U : (source s).at t=s.k*w-1 := by
    change s.k*s.w.a-1+(s.k*s.w.d)*t=s.k*w-1
    unfold w Prog.at
    rw [Nat.mul_add,Nat.mul_assoc]
    have K:=Nat.mul_pos (by omega : 0<s.k) wp
    omega
  have C : 4*(budget s).at t≤ShadowOrientedPrice43NarrowDual.score (9*j+6) true := by
    rw [B]
    change 4*(864*s.w.a-7+864*s.w.d*t)≤3456*w-28
    simp only [w,Prog.at,Nat.mul_assoc]
    omega
  have lowerSource : 68*(s.k*w)≤3456*w-28 := by
    have H:=Nat.mul_le_mul_right t h1
    simp only [w,Prog.at,Nat.mul_add,Nat.mul_assoc] at H h0 ⊢
    omega
  have ps : 0<(source s).at t := by
    rw [U]
    have K:=Nat.mul_le_mul_left s.k (show 1≤w by omega)
    simp only [Nat.mul_one] at K
    omega
  have A0 : State (badArmN s) true t := by
    change ¬Converges ((badArmN s).at t)
    rw [N]
    exact tiedDrop j LM
  have A1 : State (source s) false t := by
    change Converges ((source s).at t)
    apply ShadowOrientedRegion68V2.region LM.1 ps
    rw [U,B]
    have H : 0<s.k*w := Nat.mul_pos (by omega : 0<s.k) wpos
    omega
  exact ShadowOrientedWeightedExternalPathV2.pathSound ok.1.2 t LM.1 C A0
    (ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM.1 C A1)

end ShadowOrientedLexHighSourcesV2
