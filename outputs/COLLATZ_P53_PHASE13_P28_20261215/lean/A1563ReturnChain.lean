import A1563InitialQ

namespace A1563ReturnChain

open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def a (n : Nat) : Nat := 65807675665483609627 + 2^67*n
def z (n : Nat) : Nat := 14873716466177667 + 2*3^34*n
def Return (n m : Nat) : Prop := z n = a m

theorem books (n : Nat) :
    Path (X (a n)) 66 (X (z n)) 34 15511645512457218965
      "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOEOEEEEOEE" ∧
    Path (Y (a n)) 66 (Y (z n)) 34 287145407838392050475
      "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOEEEOOOOEO" := by
  obtain ⟨baseX,baseY⟩ := A1563InitialQ.books 0
  constructor
  · have base : Path (X (a 0)) 66 (X (z 0)) 34 15511645512457218965
        "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEEOOOOEEOEOEEEEEEEOEOEOOOEOEEEEOEE" := by
      simpa only [a,z,A1563InitialQ.Q,A1563InitialQ.Z, Nat.mul_zero,
        Nat.add_zero] using baseX
    rw [show X (a n)=X (a 0)+442721857769029238784*n by
      unfold X a; simp only [Nat.reducePow]; omega]
    rw [show X (z n)=X (z 0)+100063090197999414*n by
      unfold X z; simp only [Nat.reducePow]; omega]
    exact liftAffine (z:=6) base (by decide) (by decide) n
  · have base : Path (Y (a 0)) 66 (Y (z 0)) 34 287145407838392050475
        "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEOOOEOEEOEEEEOEEEOOOOEO" := by
      simpa only [a,z,A1563InitialQ.Q,A1563InitialQ.Z, Nat.mul_zero,
        Nat.add_zero] using baseY
    rw [show Y (a n)=Y (a 0)+3984496719921263149056*n by
      unfold Y a; simp only [Nat.reducePow]; omega]
    rw [show Y (z n)=Y (z 0)+900567811781994726*n by
      unfold Y z; simp only [Nat.reducePow]; omega]
    exact liftAffine (z:=54) base (by decide) (by decide) n

theorem z_below_a (n : Nat) : z n < a n := by
  unfold z a
  simp only [Nat.reducePow]
  omega

theorem return_lower {n m : Nat} (h : Return n m) : m < n := by
  have ha : a m < a n := by rw [← h]; exact z_below_a n
  unfold a at ha
  simp only [Nat.reducePow] at ha
  omega

private theorem pathConv {x y k o B : Nat} {s : String}
    (p : Path x k y o B s) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

theorem transferViaZ (n : Nat) (pay : Transfer (z n)) : Transfer (a n) := by
  obtain ⟨bx,byBook⟩ := books n
  intro hx
  exact (pathConv byBook).mpr (pay ((pathConv bx).mp hx))

theorem transferReturn {n m : Nat} (h : Return n m)
    (pay : Transfer (a m)) : Transfer (a n) := by
  apply transferViaZ n
  rw [h]
  exact pay

inductive Reach (exit : Nat → Prop) : Nat → Prop where
  | done (n : Nat) (he : exit n) : Reach exit n
  | step (n m : Nat) (hr : Return n m) (hm : Reach exit m) : Reach exit n

theorem reachPaid (exit : Nat → Prop)
    (payExit : ∀ n, exit n → Transfer (a n)) :
    ∀ n, Reach exit n → Transfer (a n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro reach
      cases reach with
      | done _ he => exact payExit n he
      | step _ m hr hm => exact transferReturn hr (ih m (return_lower hr) hm)

def QExit (n : Nat) : Prop := ∃ l, n=4096*l

theorem a_on_Q (l : Nat) : a (4096*l) = A1563InitialQ.Q l := by
  unfold a A1563InitialQ.Q
  simp only [Nat.reducePow]
  omega

theorem reachQPaid (rem : A1563InitialQ.OutsideQ) (n : Nat)
    (h : Reach QExit n) : Transfer (a n) := by
  apply reachPaid QExit ?_ n h
  intro k hk
  obtain ⟨l,rfl⟩ := hk
  rw [a_on_Q]
  exact A1563InitialQ.transferFamily rem l

theorem twoReturnsControl :
    Reach QExit 8086219111122719499132360869863257474477676 := by
  apply Reach.step _ 1827630730396845661923132791983900077676
  · unfold Return z a; decide
  apply Reach.step _ 413077365427355769603649434925490176
  · unfold Return z a; decide
  apply Reach.done
  exact ⟨100848966168788029688390975323606, by decide⟩

theorem twoReturnsPaid (rem : A1563InitialQ.OutsideQ) :
    Transfer (a 8086219111122719499132360869863257474477676) :=
  reachQPaid rem _ twoReturnsControl

end A1563ReturnChain
