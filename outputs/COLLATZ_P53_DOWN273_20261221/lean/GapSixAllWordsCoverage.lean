import GapSixAllWords11
import GapSixMacroCoverage
namespace GapSixAllWordsCoverage
open CollatzCharacterBridge.CoberturaInverted
theorem everyWord3 (w : List Bool) (v : Nat) (hv : v<2048) (good : GapSixAllWords11.Good v) :
    ∃ r : Nat, r < GapSixAllWords11.modulus w ∧ ∀ u : Nat,
      let t := r+GapSixAllWords11.modulus w*u
      Salida545875.Restricted (89296063004854318552147+516973857746991213182976*t) → Transfer (89296063004854318552147+516973857746991213182976*t) := by
  obtain ⟨r,rr,hall⟩ := GapSixAllWords11.meeting w v 510293682411526733624 2954312706550833698643 hv good (by decide)
  refine ⟨r,rr,?_⟩
  intro u t ih
  obtain ⟨k,eq⟩ := hall u
  exact GapSixMacroCoverage.cover8_3_0 _ k eq ih
#print axioms everyWord3

theorem everyWord26 (w : List Bool) (v : Nat) (hv : v<2048) (good : GapSixAllWords11.Good v) :
    ∃ r : Nat, r < GapSixAllWords11.modulus w ∧ ∀ u : Nat,
      let t := r+GapSixAllWords11.modulus w*u
      Salida545875.Restricted (376503761753182770320467+1550921573240973639548928*t) → Transfer (376503761753182770320467+1550921573240973639548928*t) := by
  obtain ⟨r,rr,hall⟩ := GapSixAllWords11.meeting w v 2151578519384212121759 8862938119652501095929 hv good (by decide)
  refine ⟨r,rr,?_⟩
  intro u t ih
  obtain ⟨k,eq⟩ := hall u
  exact GapSixMacroCoverage.cover8_26_1 _ k eq ih
#print axioms everyWord26

theorem everyWord60 (w : List Bool) (v : Nat) (hv : v<2048) (good : GapSixAllWords11.Good v) :
    ∃ r : Nat, r < GapSixAllWords11.modulus w ∧ ∀ u : Nat,
      let t := r+GapSixAllWords11.modulus w*u
      Salida545875.Restricted (1295568397747833815979091+4652764719722920918646784*t) → Transfer (1295568397747833815979091+4652764719722920918646784*t) := by
  obtain ⟨r,rr,hall⟩ := GapSixAllWords11.meeting w v 7403689997696805363791 26588814358957503287787 hv good (by decide)
  refine ⟨r,rr,?_⟩
  intro u t ih
  obtain ⟨k,eq⟩ := hall u
  exact GapSixMacroCoverage.cover8_60_2 _ k eq ih
#print axioms everyWord60

end GapSixAllWordsCoverage
