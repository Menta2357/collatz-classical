import A797Row

namespace A797Restore

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

def a (q : Nat) : Nat := 797+2048*q
def b (q : Nat) : Nat := 448+1152*q
abbrev Remaining0 : Prop := A797Prelude.Exterior797

theorem books (q : Nat) :
    Path (X (a q)) 6 (1010+2592*q) 3 29 "OEOOEE" ∧
    Path (X (b q)) 2 (1010+2592*q) 1 2 "EO" ∧
    Path (Y (a q)) 4 (Y (b q)) 2 5 "OOEE" ∧
    Path (Y (b q)) 0 (Y (b q)) 0 0 "" := by
  refine ⟨?_,?_,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  · have book : Path 2393 6 1010 3 29 "OEOOEE" := by unfold Path; decide +kernel
    rw [show X (a q)=2393+6144*q by unfold X a; omega]
    exact liftAffine (z:=96) book (by decide) (by decide) q
  · have book : Path 1346 2 1010 1 2 "EO" := by unfold Path; decide +kernel
    rw [show X (b q)=1346+3456*q by unfold X b; omega]
    exact liftAffine (z:=864) book (by decide) (by decide) q
  · have book : Path 21539 4 12116 2 5 "OOEE" := by unfold Path; decide +kernel
    rw [show Y (a q)=21539+55296*q by unfold Y a; omega]
    rw [show Y (b q)=12116+31104*q by unfold Y b; omega]
    exact liftAffine (z:=3456) book (by decide) (by decide) q

theorem smaller (q : Nat) : b q < a q := by unfold b a; omega

private theorem pathConv {x y k o B : Nat} {s : String}
    (p : Path x k y o B s) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {s t : String}
    (left : Path x k m o B s) (right : Path y l m p C t) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem transferViaB (q : Nat) (payB : Transfer (b q)) : Transfer (a q) := by
  obtain ⟨ax,bx,ay,byBook⟩ := books q
  intro hx
  exact (meeting byBook ay).mp (payB ((meeting ax bx).mp hx))

theorem transferFamily (rem : Remaining0) (q : Nat) : Transfer (a q) := by
  apply transferViaB q
  change Transfer (448+1152*q)
  exact A797Row.payRow43 (A797Order.restore1387 rem) q

theorem restore (rem : Remaining0) :
    CollatzResidualBase0Rank0A1119171387.Remaining0 := by
  have out := A797Order.restore1387 rem
  intro i ha hf n443 n205 n343 n38 notJoint
  by_cases phase : A797Prelude.Phase797 i
  · have eq : i=a (i/2048) := by unfold A797Prelude.Phase797 a at *; omega
    rw [eq]
    exact transferFamily rem _
  · exact out i ha hf n443 n205 n343 n38 phase

theorem remaining_iff :
    CollatzResidualBase0Rank0A1119171387.Remaining0 ↔ Remaining0 := by
  constructor
  · exact A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h)
  · exact restore

theorem fresh2845 :
    A11OrderedRestoration.Admitted 2845 ∧
    ¬A11OrderedRestoration.JointHit 2845 ∧ A797Prelude.Phase797 2845 := by
  obtain ⟨hadmit,houtside⟩ := CollatzResidualBase0Rank0A1119171387.pending2845
  exact ⟨hadmit,houtside,by unfold A797Prelude.Phase797; decide⟩

end A797Restore
