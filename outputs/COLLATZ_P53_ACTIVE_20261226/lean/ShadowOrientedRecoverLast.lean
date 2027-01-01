import ShadowOrientedLastRung
namespace ShadowOrientedRecoverLast
open ShadowOrientedHeightVariableEdge ShadowOrientedHeightGrowth ShadowOrientedHeightPeriod
open ShadowOrientedLexMinimum ShadowOrientedLastRung CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem childEquation {m q c d : Nat} (D : Core m d)
    (eq : 4*idx m d+3=3^q*c) :
    2^(m+22)*d=3^(q+2)*c+1 := by
  have I := indexEq D
  unfold X at I
  calc
    _ = 4*(2^(m+20)*d) := scale m d
    _ = 9*(4*idx m d+3)+1 := by omega
    _ = _ := by
      rw [eq,Nat.pow_add 3 q 2,show (3:Nat)^2=9 by decide,
        Nat.mul_comm (3^q) 9,Nat.mul_assoc]

/-- Recover a previous high edge from a ternary divisor of the child,
    whenever the dyadic root congruence is compatible. -/
theorem reconstruct {m q c d s : Nat} (bound : 14+s≤q) (D : Core m d)
    (co : c%2=1) (eq : 4*idx m d+3=3^q*c)
    (guard : (2^(q+6-s)*c)%9=7) :
    ∃ n, n+20=q+6-s ∧ Core n c ∧ Holds (edge n m s) c d := by
  let n := q-(14+s)
  have E : n+20=q+6-s := by unfold n; omega
  have P : n+16+s=q+2 := by unfold n; omega
  refine ⟨n,E,⟨co,?_⟩,?_⟩
  · rw [E]; exact guard
  · change 2^(m+22)*d=3^(n+16+s)*c+1
    rw [P]; exact childEquation D eq

theorem lastGuard5 {m q c d : Nat} (hi : 19≤q) (D : Core m d)
    (co : c%2=1) (eq : 4*idx m d+3=3^q*c)
    (g : (2^(q+1)*c)%9=7) (r : Bool) :
    ¬LexMinimum (idx m d) r := by
  have G : (2^(q+6-5)*c)%9=7 := by
    rw [show q+6-5=q+1 by omega]; exact g
  obtain ⟨n,_,C,H⟩ := reconstruct (s:=5) (by omega) D co eq G
  exact excludeLast (Or.inr rfl) C D.1 H r

theorem lastGuard4 {m q c d : Nat} (hi : 18≤q) (D : Core m d)
    (co : c%2=1) (eq : 4*idx m d+3=3^q*c)
    (g : (2^(q+2)*c)%9=7) (r : Bool) :
    ¬LexMinimum (idx m d) r := by
  have G : (2^(q+6-4)*c)%9=7 := by
    rw [show q+6-4=q+2 by omega]; exact g
  obtain ⟨n,_,C,H⟩ := reconstruct (s:=4) (by omega) D co eq G
  exact excludeLast (Or.inl rfl) C D.1 H r

/-- Child-side criterion: no assumption that a predecessor has already
    been found or paid. All actual children in these two guards are excluded. -/
theorem childGuard {m q c d : Nat} (D : Core m d)
    (co : c%2=1) (eq : 4*idx m d+3=3^q*c)
    (g : (19≤q ∧ (2^(q+1)*c)%9=7) ∨ (18≤q ∧ (2^(q+2)*c)%9=7))
    (r : Bool) : ¬LexMinimum (idx m d) r := by
  rcases g with ⟨h,G⟩|⟨h,G⟩
  · exact lastGuard5 h D co eq G r
  · exact lastGuard4 h D co eq G r
end ShadowOrientedRecoverLast
