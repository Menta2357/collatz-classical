import GapSixAlternateLift
import GapSixMacroCoverage
namespace GapSixAlternateCoverage
open CollatzCharacterBridge.CoberturaInverted
theorem everyAlternate3 (w : List Bool) (h : Nat) :
    ∃ r : Nat, r < GapSixAllWordsAt.modulus (2*h+13) w ∧ ∀ u : Nat,
      let t := r+GapSixAllWordsAt.modulus (2*h+13) w*u
      Salida545875.Restricted (89296063004854318552147+516973857746991213182976*t) → Transfer (89296063004854318552147+516973857746991213182976*t) := by
  obtain ⟨r,rr,hall⟩ := GapSixAlternateLift.meeting w h 510293682411526733624 2954312706550833698643 (by decide)
  refine ⟨r,rr,?_⟩
  intro u t ih
  obtain ⟨k,eq⟩ := hall u
  exact GapSixMacroCoverage.cover8_3_0 _ k eq ih
#print axioms everyAlternate3

theorem everyAlternate26 (w : List Bool) (h : Nat) :
    ∃ r : Nat, r < GapSixAllWordsAt.modulus (2*h+13) w ∧ ∀ u : Nat,
      let t := r+GapSixAllWordsAt.modulus (2*h+13) w*u
      Salida545875.Restricted (376503761753182770320467+1550921573240973639548928*t) → Transfer (376503761753182770320467+1550921573240973639548928*t) := by
  obtain ⟨r,rr,hall⟩ := GapSixAlternateLift.meeting w h 2151578519384212121759 8862938119652501095929 (by decide)
  refine ⟨r,rr,?_⟩
  intro u t ih
  obtain ⟨k,eq⟩ := hall u
  exact GapSixMacroCoverage.cover8_26_1 _ k eq ih
#print axioms everyAlternate26

theorem everyAlternate60 (w : List Bool) (h : Nat) :
    ∃ r : Nat, r < GapSixAllWordsAt.modulus (2*h+13) w ∧ ∀ u : Nat,
      let t := r+GapSixAllWordsAt.modulus (2*h+13) w*u
      Salida545875.Restricted (1295568397747833815979091+4652764719722920918646784*t) → Transfer (1295568397747833815979091+4652764719722920918646784*t) := by
  obtain ⟨r,rr,hall⟩ := GapSixAlternateLift.meeting w h 7403689997696805363791 26588814358957503287787 (by decide)
  refine ⟨r,rr,?_⟩
  intro u t ih
  obtain ⟨k,eq⟩ := hall u
  exact GapSixMacroCoverage.cover8_60_2 _ k eq ih
#print axioms everyAlternate60

end GapSixAlternateCoverage
