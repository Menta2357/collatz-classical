import ShadowOrientedLexTiedExtraRows
namespace ShadowOrientedLexTiedResidual16V2
open ShadowOrientedLexTiedDrop ShadowOrientedRegionLexMinimum
open ShadowOrientedLexTiedDropRows (fits)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def bad : List Nat := [63,223,319,351,511,543,607,799,927,1087,1183,1215,1375,1407,1471,1663]
def covered (r : Nat) : Bool :=
  ShadowOrientedLexTiedDropRows.covered r || ShadowOrientedLexTiedExtraRows.covered r

theorem periods1 : ShadowOrientedLexTiedDropRows.rows.all (fun s => decide (1728%s.j.d=0))=true := by decide +kernel
theorem periods2 : ShadowOrientedLexTiedExtraRows.rows.all (fun s => decide (1728%s.j.d=0))=true := by decide +kernel

theorem fitsLift (s : Row) (period : 1728%s.j.d=0) {r : Nat} (h : fits r s=true) (t : Nat) :
    fits (r+1728*t) s=true := by
  simp only [fits,decide_eq_true_eq] at *
  refine ⟨h.1,by omega,?_⟩
  rw [show r+1728*t-s.j.a=(r-s.j.a)+1728*t by omega,Nat.add_mod,Nat.mul_mod,h.2.2,period]
  simp

theorem liftCovered {r : Nat} (h : covered r=true) (t : Nat) :
    covered (r+1728*t)=true := by
  simp only [covered,Bool.or_eq_true] at *
  rcases h with L|R
  · obtain ⟨s,hm,fit⟩:=List.any_eq_true.mp L
    have H := List.all_eq_true.mp periods1 s hm
    exact .inl (List.any_eq_true.mpr ⟨s,hm,fitsLift s (of_decide_eq_true H) fit t⟩)
  · obtain ⟨s,hm,fit⟩:=List.any_eq_true.mp R
    have H := List.all_eq_true.mp periods2 s hm
    exact .inr (List.any_eq_true.mpr ⟨s,hm,fitsLift s (of_decide_eq_true H) fit t⟩)

theorem table : (List.range 1728).all
    (fun r => decide (r=0 ∨ r∈bad) || covered r)=true := by decide +kernel

theorem excludesCovered (j : Nat) (hc : covered j=true) : ¬LMin (9*j+6) true := by
  simp only [covered,Bool.or_eq_true] at hc
  rcases hc with h|h
  · exact ShadowOrientedLexTiedDropRows.exclude j h
  · exact ShadowOrientedLexTiedExtraRows.exclude j h

/-- All but sixteen explicit residue classes of the whole reverse family,
including the only small head j=0. -/
theorem exclude {j : Nat} (guard : j%1728∉bad) : ¬LMin (9*j+6) true := by
  let r:=j%1728
  let t:=j/1728
  have E : j=r+1728*t := by unfold r t; omega
  have H := List.all_eq_true.mp table r (List.mem_range.mpr (by unfold r; omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at H
  rcases H with (R|B)|C
  · by_cases zero : j=0
    · rw [zero]
      intro LM
      exact ShadowOrientedLexTiedDrop.tiedDrop 0 LM ⟨1,by decide +kernel⟩
    · have P : covered 1728=true := by decide +kernel
      have J : j=1728+1728*(t-1) := by omega
      rw [J]
      exact excludesCovered _ (liftCovered P (t-1))
  · exact False.elim (guard B)
  · rw [E]
    exact excludesCovered _ (liftCovered C t)
end ShadowOrientedLexTiedResidual16V2
