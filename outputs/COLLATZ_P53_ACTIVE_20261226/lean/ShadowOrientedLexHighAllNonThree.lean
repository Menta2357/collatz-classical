import ShadowOrientedLexHighTight
namespace ShadowOrientedLexHighAllNonThree
open ShadowOrientedLexHighSourcesV2 ShadowOrientedRegionLexMinimum
open Phase85Unweighted
set_option maxHeartbeats 1500000
def row1 : Row := ⟨⟨1,3⟩,48,⟨1139,3456⟩,[⟨.backward,⟨190,576⟩⟩,⟨.backward,⟨380,1152⟩⟩,⟨.backward,⟨253,768⟩⟩,⟨.backward,⟨506,1536⟩⟩,⟨.lift ⟨168,512⟩,⟨4556,13824⟩⟩,⟨.forward,⟨2278,6912⟩⟩,⟨.forward,⟨1139,3456⟩⟩],[⟨.forward,⟨71,216⟩⟩,⟨.lift ⟨23,72⟩,⟨641,1944⟩⟩,⟨.backward,⟨1282,3888⟩⟩,⟨.backward,⟨2564,7776⟩⟩,⟨.backward,⟨1709,5184⟩⟩,⟨.backward,⟨1139,3456⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel
def row2 : Row := ⟨⟨2,3⟩,48,⟨127,192⟩,[⟨.backward,⟨127,192⟩⟩],[⟨.forward,⟨143,216⟩⟩,⟨.backward,⟨286,432⟩⟩,⟨.backward,⟨572,864⟩⟩,⟨.backward,⟨1144,1728⟩⟩,⟨.backward,⟨2288,3456⟩⟩,⟨.drop ⟨84,128⟩,⟨254,384⟩⟩,⟨.forward,⟨127,192⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel

theorem exclude {w : Nat} (hw : w%3≠0) : ¬LMin (9*(32*w-1)+6) true := by
  have E : w%3=1 ∨ w%3=2 := by omega
  rcases E with H|H
  · have W : w=1+3*(w/3) := by omega
    rw [W]
    exact excludeRow row1 ok1 (w/3)
  · have W : w=2+3*(w/3) := by omega
    rw [W]
    exact excludeRow row2 ok2 (w/3)
end ShadowOrientedLexHighAllNonThree
