import ShadowOrientedPrice43SelectiveChecker
namespace ShadowOrientedPrice43Uniform
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedChecker ShadowOrientedPrice43Selective
open ShadowOrientedPrice43SelectiveChecker (edgePaid certPaid)
set_option maxHeartbeats 1500000

def rebase (p : Prog) (k m : Nat) : Prog := ⟨p.at k,p.d*m⟩
theorem rebaseAt (p : Prog) (k m t : Nat) :
    (rebase p k m).at t=p.at (k+m*t) := by
  simp only [rebase,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

/-- Affine high flags can be constant true or impossible by a gcd guard. -/
theorem highExpr (p : Prog) (t : Nat) :
    9*p.at t+7=(9*p.a+7)+(9*p.d)*t := by
  simp only [Prog.at,Nat.mul_add,Nat.mul_assoc]
  ac_rfl

theorem highAlways (p : Prog) (t : Nat)
    (A : (9*p.a+7)%2048=0) (D : (9*p.d)%2048=0) :
    (9*p.at t+7)%2048=0 := by
  rw [highExpr]
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_add (Nat.dvd_of_mod_eq_zero A)
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero D) t))

theorem highNever (p : Prog) (t : Nat)
    (A : (9*p.a+7)%(Nat.gcd (9*p.d) 2048)≠0) :
    (9*p.at t+7)%2048≠0 := by
  intro H
  have E := Nat.dvd_trans (Nat.gcd_dvd_right (9*p.d) 2048) (Nat.dvd_of_mod_eq_zero H)
  rw [highExpr] at E
  have D := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left (9*p.d) 2048) t
  exact A (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_left D).mpr E))

def upper (p : Prog) (r : Bool) : Nat :=
  if r then 3 else if (9*p.a+7)%(Nat.gcd (9*p.d) 2048)=0 then 4 else 3
def lower (p : Prog) (r : Bool) : Nat :=
  if r then 3 else if (9*p.a+7)%2048=0 ∧ (9*p.d)%2048=0 then 4 else 3

theorem upperSound (p : Prog) (r : Bool) (t : Nat) :
    ShadowOrientedPrice43Selective.score (p.at t) r≤upper p r * value (p.at t) r := by
  cases r
  · unfold ShadowOrientedPrice43Selective.score upper value
    simp only [Bool.false_eq_true,if_false]
    by_cases H : (9*p.a+7)%(Nat.gcd (9*p.d) 2048)=0
    · rw [if_pos H]; split <;> omega
    · rw [if_neg H,if_neg (highNever p t H)]
      exact Nat.le_refl _
  · exact Nat.le_refl _

theorem lowerSound (p : Prog) (r : Bool) (t : Nat) :
    lower p r * value (p.at t) r≤ShadowOrientedPrice43Selective.score (p.at t) r := by
  cases r
  · unfold ShadowOrientedPrice43Selective.score lower value
    simp only [Bool.false_eq_true,if_false]
    by_cases H : (9*p.a+7)%2048=0 ∧ (9*p.d)%2048=0
    · rw [if_pos H,if_pos (highAlways p t H.1 H.2)]
      exact Nat.le_refl _
    · rw [if_neg H]; split <;> omega
  · exact Nat.le_refl _

def priced (p : Prog) (r : Bool) (k : Nat) : Prog :=
  ⟨k*(badArm p r).a,k*(badArm p r).d⟩
theorem pricedAt (p : Prog) (r : Bool) (k t : Nat) :
    (priced p r k).at t=k*value (p.at t) r := by
  rw [←badValue]
  simp only [priced,Prog.at,Nat.mul_add,Nat.mul_assoc]

def paidBound (root src : Prog) (rev direction : Bool) (k m : Nat) : Bool :=
  let p:=rebase src k m
  let q:=rebase root k m
  less (priced p direction (upper p direction)) (priced q rev (lower q rev))

theorem boundSound {root src : Prog} {rev direction : Bool} {k m : Nat}
    (ok : paidBound root src rev direction k m=true) (t : Nat) :
    ShadowOrientedPrice43Selective.score (src.at (k+m*t)) direction < ShadowOrientedPrice43Selective.score (root.at (k+m*t)) rev := by
  have U:=upperSound (rebase src k m) direction t
  have L:=lowerSound (rebase root k m) rev t
  have H:=lessSound ok t
  rw [pricedAt,pricedAt] at H
  have T:=Nat.lt_of_le_of_lt U (Nat.lt_of_lt_of_le H L)
  rw [rebaseAt,rebaseAt] at T
  exact T

def uniformEdge (root : Prog) (rev bad : Bool) (k m : Nat) (e : Edge) : Bool :=
  match e.op with
  | .lift j => paidBound root j rev bad k m
  | .drop j => paidBound root j rev (!bad) k m
  | _ => true

theorem uniformEdgeSound {root : Prog} {rev bad : Bool} {k m : Nat} {e : Edge}
    (ok : uniformEdge root rev bad k m e=true) (t : Nat) :
    edgePaid root rev bad (k+m*t) e=true := by
  obtain ⟨op,dst⟩:=e
  cases op with
  | forward => rfl
  | backward => rfl
  | lift j => exact decide_eq_true (boundSound ok t)
  | drop j => exact decide_eq_true (boundSound ok t)

def uniform (c : Cert) (k m : Nat) : Bool :=
  c.badPath.all (uniformEdge c.root c.rev true k m) &&
  c.goodPath.all (uniformEdge c.root c.rev false k m)

theorem certSound (c : Cert) (validc : valid c=true) {k m : Nat}
    (ok : uniform c k m=true) (t : Nat) : ¬WMin (c.root.at (k+m*t)) c.rev := by
  apply ShadowOrientedPrice43SelectiveChecker.sound c validc (k+m*t)
  simp only [uniform,Bool.and_eq_true,List.all_eq_true] at ok
  simp only [certPaid,Bool.and_eq_true,List.all_eq_true]
  exact ⟨fun e h => uniformEdgeSound (ok.1 e h) t,
    fun e h => uniformEdgeSound (ok.2 e h) t⟩
end ShadowOrientedPrice43Uniform
