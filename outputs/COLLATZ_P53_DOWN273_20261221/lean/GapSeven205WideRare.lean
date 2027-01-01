import GapSeven205WideCollision
namespace GapSeven205WideRare
open Lean
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205ExteriorBase
set_option maxHeartbeats 150000000
local elab "wpath " p:str : term =>
  let nm := Name.str (Name.num (Name.str (Name.str Name.anonymous "_private") "Phase1107DoubleWide") 0) "Phase1107DoubleWide"
  return mkConst (Name.str nm p.getString)

theorem doubleWideFrom (u : Nat) (h1 : Transfer (1778073289+2717908992*u))
  (h2 : Transfer (562593499+859963392*u)) (h3 : Transfer (3086931+4718592*u))
  (h4 : Transfer (83347185+127401984*u)) :
    Transfer (11239179347+17179869184*u) := by
  intro hx
  have x0 := (P53Three.meeting ((wpath "path0_0") u) ((wpath "path0_1") u)).mp hx
  have x1 := (P53Three.meeting ((wpath "path1_0") u) ((wpath "path1_1") u)).mp (h1 x0)
  have x2 := (P53Three.meeting ((wpath "path2_0") u) ((wpath "path2_1") u)).mp (h2 x1)
  have x3 := (P53Three.meeting ((wpath "path3_0") u) ((wpath "path3_1") u)).mp (h3 x2)
  exact (P53Three.meeting ((wpath "path4_0") u) ((wpath "path4_1") u)).mp (h4 x3)

theorem closeRare (z : Nat) (ext : Anchors) : Transfer (157725373326061606659651797077+534790096971284278756421664768*z) := by
  have hb : Transfer (GapSeven205WideCollision.b (79169533+268435456*z)) := by
    rw [show GapSeven205WideCollision.b (79169533+268435456*z) =
      11239179347+17179869184*(2249013616679+7625597484987*z) by unfold GapSeven205WideCollision.b; omega]
    apply doubleWideFrom
    · rw [show 1778073289+2717908992*(2249013616679+7625597484987*z) = (6112614331904073350857+20725679973818752303104*z) by omega]
      exact payOutside (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) z ext
        (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 562593499+859963392*(2249013616679+7625597484987*z) = (1934069378454023208667+6557734679216089595904*z) by omega]
      exact payOutside (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) z ext
        (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 3086931+4718592*(2249013616679+7625597484987*z) = (10612177659555682899+35982083287879778304*z) by omega]
      exact payOutside (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) z ext
        (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
    · rw [show 83347185+127401984*(2249013616679+7625597484987*z) = (286528796808003438321+971516248772754014208*z) by omega]
      exact payOutside (a:=157725373326061606659651797077) (d:=534790096971284278756421664768) z ext
        (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide)
  rw [show (157725373326061606659651797077+534790096971284278756421664768*z)=51838326538899554389+498062089990157893632*(2+4*(79169533+268435456*z)) by omega]
  apply GapSeven205WidePilot.fromB
  rw [show 12698760911155+122009559759792*(2+4*(79169533+268435456*z)) =
    GapSeven205WideCollision.b (79169533+268435456*z) by unfold GapSeven205WideCollision.b; omega]
  exact hb

#print axioms doubleWideFrom
#print axioms closeRare
end GapSeven205WideRare
