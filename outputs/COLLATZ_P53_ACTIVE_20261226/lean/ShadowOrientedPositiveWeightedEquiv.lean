import ShadowOrientedWeightedExternalPathV2
namespace ShadowOrientedPositiveWeightedEquiv
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedChecker ShadowOrientedPositiveTightChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

/-- Recover any two-column atlas row under a single EXTERNAL oriented
minimum, regardless of which normalized column is the known one. -/
theorem noDiscord {a : Nat} {rev : Bool} (LM : WMin a rev)
    (phase orient : Bool) (d : Nat) (hd : d%2=1)
    (bound : 4*(34*(27*d))≤ShadowOrientedPrice43NarrowDual.score a rev)
    (HX : if orient then ¬Converges (if phase then 27*d+1 else 2*(27*d)+1)
          else Converges (if phase then 27*d+1 else 2*(27*d)+1))
    (HY : if orient then Converges (if phase then 2*(27*d)+1 else 3*(27*d)+1)
          else ¬Converges (if phase then 2*(27*d)+1 else 3*(27*d)+1)) : False := by
  let i:=(d%64)/2
  let t:=d/64
  have I : i<32 := by unfold i; omega
  have D : d=2*i+1+64*t := by unfold i t; omega
  obtain ⟨c,ok,A,B⟩:=ShadowOrientedPositiveCompleteV2.rowCover phase orient i I
  have V : c.v.at t=27*d := by unfold Prog.at; rw [A,B,D]; omega
  have H0 : 4*(tightBudget c.v phase orient).at t≤ShadowOrientedPrice43NarrowDual.score a rev := by
    rw [tightBudgetAt,V]
    cases orient <;> cases phase <;> simp <;> omega
  have X0 : State (x c.v phase) orient t := by unfold State; rw [xAt,V]; exact HX
  have Y0 : State (y c.v phase) (!orient) t := by
    unfold State
    rw [yAt,V]
    cases orient <;> exact HY
  simp only [ShadowOrientedPositiveTightChecker.valid,Bool.and_eq_true] at ok
  have A0:=ShadowOrientedWeightedExternalPathV2.pathSound ok.1 t LM H0 X0
  have B0:=ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM H0 Y0
  cases orient
  · exact B0 A0
  · exact A0 B0

theorem pair {a : Nat} {rev : Bool} (LM : WMin a rev)
    (phase : Bool) (d : Nat) (hd : d%2=1) (bound : 4*(34*(27*d))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (if phase then 27*d+1 else 2*(27*d)+1) ↔
    Converges (if phase then 2*(27*d)+1 else 3*(27*d)+1) := by
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hy
    exact noDiscord LM phase false d hd bound hx hy
  · intro hy
    apply Classical.byContradiction
    intro hx
    exact noDiscord LM phase true d hd bound hx hy

theorem triple {a : Nat} {rev : Bool} (LM : WMin a rev)
    (d : Nat) (hd : d%2=1) (bound : 4*(34*(27*d))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d+1) ↔ Converges (3*(27*d)+1) :=
  (pair LM true d hd bound).trans (pair LM false d hd bound)

theorem chain {a : Nat} {rev : Bool} (LM : WMin a rev)
    (d k : Nat) (hd : d%2=1) (bound : 4*(34*(27*(3^k*d)))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d+1) ↔ Converges (27*(3^k*d)+1) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have H : 4*(34*(27*d))≤ShadowOrientedPrice43NarrowDual.score a rev := by
      have P : 1≤3^(k+1) := Nat.pow_pos (by decide)
      have L := Nat.mul_le_mul_right d P
      simp only [Nat.one_mul] at L
      omega
    have dt : (3*d)%2=1 := by rw [Nat.mul_mod,hd]
    have E : 3^k*(3*d)=3^(k+1)*d := by rw [Nat.pow_succ,Nat.mul_assoc]
    have E0 : 3*(27*d)+1=27*(3*d)+1 := by omega
    rw [←E] at bound ⊢
    have T:=triple LM d hd H
    rw [E0] at T
    exact T.trans (ih (3*d) dt bound)
end ShadowOrientedPositiveWeightedEquiv
