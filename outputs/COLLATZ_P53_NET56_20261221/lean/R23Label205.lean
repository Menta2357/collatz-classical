import Exterior87
import R23EvenRule

namespace R23Label205
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

abbrev a (w : Nat) : Nat := R23EvenRule.a w
def b (w : Nat) : Nat := 1326481869+6530347008*w

theorem oddA (w : Nat) : (a w)%2=1 := by unfold a R23EvenRule.a; omega
theorem oddB (w : Nat) : (b w)%2=1 := by unfold b; omega
theorem below (w : Nat) : b w < a w := by unfold b a R23EvenRule.a; omega

/-- Physical books from the two actual Y labels. -/
theorem originY (w : Nat) : Path (Y (a w)) 33
    (2124767468+10460353203*w) 15 4582282777
    "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEE" := by
  have p := R23EvenRule.prefixY w
  rw [show 3*R23EvenRule.M w-1=2124767468+10460353203*w by
      unfold R23EvenRule.M; omega] at p
  exact p

theorem sourceY (w : Nat) : Path (Y (b w)) 12
    (2124767468+10460353203*w) 5 1559 "OOEEOEEEOOEE" := by
  have book : Path 35815010483 12 2124767468 5 1559 "OOEEOEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (b w)=35815010483+176319369216*w by unfold Y b; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) w

theorem yEquivalent (w : Nat) : Converges (Y (a w)) ↔ Converges (Y (b w)) :=
  P53Three.meeting (originY w) (sourceY w)

/-- The smaller odd label also satisfies the fixed 523 rank inequality. -/
theorem price (w : Nat) : NewDown (a w) (b w) :=
  AutoRank.sound weights522
    ⟨47110604851,231928233984,1326481869,6530347008⟩
    (by decide +kernel) w

def Exterior61and87R23 : Prop :=
  ∀ i : Nat, i%2=1 → i%32≠13 → i%110592≠61 → i%110592≠87 →
    (∀ w, i≠a w) → Converges (Y i)

/-- A separate odd-label equivalence; it does not assert this exterior. -/
theorem collatzIffExterior61and87R23 :
    LabelsOdd.Collatz ↔ Exterior61and87R23 := by
  constructor
  · intro h i _ _ _ _ _
    exact h (Y i) (by unfold Y; omega)
  · intro hex
    apply LabelsOdd.allPositive_of_oddY
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases hit205 : ∃ w, i=a w
      · obtain ⟨w,eq⟩ := hit205
        have hb : Converges (Y (b w)) := ih (b w) (by rw [eq]; exact below w) (oddB w)
        rw [eq]
        exact (yEquivalent w).mpr hb
      by_cases thirteen : i%32=13
      · let q := i/32
        have eq : i=13+32*q := by unfold q; omega
        have smaller : 7+18*q<i := by omega
        have hc := ih (7+18*q) smaller (by omega)
        rw [eq]
        exact (converges_shift (Y (13+32*q)) 4).mp
          (by rwa [(LabelsOdd.phase13_book q).1])
      by_cases hit61 : i%110592=61
      · let t := i/110592
        have eq : i=Nexo61OddLabel.a t := by unfold Nexo61OddLabel.a t; omega
        have lt : Nexo61OddLabel.b t<i := by rw [eq]; unfold Nexo61OddLabel.a Nexo61OddLabel.b; omega
        have odd : Nexo61OddLabel.b t%2=1 := by unfold Nexo61OddLabel.b; omega
        have reached := (converges_shift (Y (Nexo61OddLabel.b t)) 8).mpr
          (ih (Nexo61OddLabel.b t) lt odd)
        rw [(Nexo61OddLabel.source t).1] at reached
        rw [eq]
        exact (converges_shift (Y (Nexo61OddLabel.a t)) 12).mp
          (by rwa [(Nexo61OddLabel.origin t).1])
      by_cases hit87 : i%110592=87
      · let t := i/110592
        have eq : i=Nexo61OddLabel.a87 t := by unfold Nexo61OddLabel.a87 t; omega
        have lt : Nexo61OddLabel.b87 t<i := by rw [eq]; unfold Nexo61OddLabel.a87 Nexo61OddLabel.b87; omega
        have odd : Nexo61OddLabel.b87 t%2=1 := by unfold Nexo61OddLabel.b87; omega
        have reached := (converges_shift (Y (Nexo61OddLabel.b87 t)) 10).mpr
          (ih (Nexo61OddLabel.b87 t) lt odd)
        rw [(Nexo61OddLabel.source87 t).1] at reached
        rw [eq]
        exact (converges_shift (Y (Nexo61OddLabel.a87 t)) 12).mp
          (by rwa [(Nexo61OddLabel.origin87 t).1])
      · exact hex i hi thirteen hit61 hit87 (fun w h => hit205 ⟨w,h⟩)

/-- This is exactly the missing implication for phase-51 Transfer. -/
def Debt (w : Nat) : Prop := Converges (X (a w)) → Converges (Y (b w))

theorem transferIffDebt (w : Nat) : Transfer (a w) ↔ Debt w := by
  constructor
  · intro ht hx
    exact (yEquivalent w).mp (ht hx)
  · intro hd hx
    exact (yEquivalent w).mpr (hd hx)

def Family (i : Nat) : Prop := ∃ w, i=a w
def RemainingR23 : Prop :=
  Dual51.Rest (fun i => Joint51.Extra i ∨ Family i)

theorem oldToNew (rem : CollatzResidualBase0Rank0P53Phase51.Remaining0) :
    RemainingR23 := by
  intro i hi h135 hcovered hrest
  exact rem i hi h135 hcovered (fun he => hrest (Or.inl he))

theorem restoreOfDebt (debt : ∀ w, Debt w) (rem : RemainingR23) :
    CollatzResidualBase0Rank0P53Phase51.Remaining0 := by
  intro i hi h135 hcovered hextra
  by_cases hf : Family i
  · obtain ⟨w,rfl⟩ := hf
    exact (transferIffDebt w).mpr (debt w)
  · exact rem i hi h135 hcovered (by
      rintro (he | hfamily)
      · exact hextra he
      · exact hf hfamily)

/-- Conditional adapter only: no proof of `Debt` is hidden here. -/
theorem residualIffOfDebt (debt : ∀ w, Debt w) :
    CollatzResidualBase0Rank0P53Phase51.Remaining0 ↔ RemainingR23 :=
  ⟨oldToNew,restoreOfDebt debt⟩

end R23Label205
