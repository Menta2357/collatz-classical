import ShadowOrientedRegion68V2
namespace ShadowOrientedRegionEntryV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

def weight (p : Prog) (rev : Bool) : Nat :=
  if rev then if p.a%8192=5460 ∧ p.a%3=2 then 3 else 4
  else if p.a%8192=8191 ∧ p.a%3≠0 then 3 else 4

def price (p : Prog) (rev : Bool) : Prog :=
  ⟨weight p rev*(badArm p rev).a,weight p rev*(badArm p rev).d⟩

theorem affineMod {p : Prog} {m : Nat} (h : p.d%m=0) (t : Nat) :
    p.at t%m=p.a%m := by
  unfold Prog.at
  rw [Nat.add_mod,Nat.mul_mod,h]
  simp

theorem priceAt (p : Prog) (rev : Bool) (t : Nat)
    (h8 : p.d%8192=0) (h3 : p.d%3=0) :
    (price p rev).at t=ShadowOrientedPrice43NarrowDual.score (p.at t) rev := by
  have E := affineMod h8 t
  have F := affineMod h3 t
  have H : (price p rev).at t=weight p rev*(badArm p rev).at t := by
    unfold price Prog.at
    simp only [Nat.mul_add,Nat.mul_assoc]
  rw [H,badValue]
  cases rev <;> simp [weight,ShadowOrientedPrice43NarrowDual.score,value,E,F] <;> split <;> simp_all

structure Row where
  root : Prog
  rev : Bool
  budget : Prog
  terminal : Prog
  path : List Edge

def valid (s : Row) : Bool :=
  decide (s.root.d%8192=0 ∧ s.root.d%3=0 ∧ 0<s.terminal.a ∧
    4*s.budget.a≤(price s.root s.rev).a ∧ 4*s.budget.d≤(price s.root s.rev).d ∧
    68*(s.terminal.a+1)≤(price s.root s.rev).a ∧ 68*s.terminal.d≤(price s.root s.rev).d) &&
  ShadowOrientedExternalChecker.pathOK s.budget true (badArm s.root s.rev) s.terminal s.path

/-- A certified path starting from the nonconvergent arm enters the
convergent region. No second source or convergence premise is needed. -/
theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬WMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok.1 with ⟨h8,h3,pos,b0,b1,p0,p1⟩
  have P := priceAt s.root s.rev t h8 h3
  have B : 4*s.budget.at t≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t b1
    unfold Prog.at
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  have regionPrice : 68*(s.terminal.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.terminal.at t := by unfold Prog.at; omega
  have init : State (badArm s.root s.rev) true t := by
    change ¬Converges ((badArm s.root s.rev).at t)
    rw [badValue]
    cases R : s.rev
    · simp [R,value] at *; exact LM.1.2
    · simp [R,value] at *; exact LM.1.2
  have bad := ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM B init
  exact bad (ShadowOrientedRegion68V2.region LM termPos regionPrice)

end ShadowOrientedRegionEntryV2
