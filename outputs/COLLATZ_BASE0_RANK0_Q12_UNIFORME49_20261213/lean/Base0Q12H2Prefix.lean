import CollatzResidualBase0Rank0Q12H3Complete

namespace Base0Q12H2Prefix

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (j : Nat) := 186773283746309254833+747093134985236840448*j
def b (j : Nat) := 110680464442257336199+442721857769029238784*j
def c (j : Nat) := 11994027762626595639+47976111050506371072*j
def g (j : Nat) := 64840882448303635797+259363529793214481088*j
def t (j : Nat) := 1477156353275417203019+5908625413101667397286*j

theorem aEq (j : Nat) : a j=Base0Corte58Q12.aQ (2+8*j) := by
  unfold a Base0Corte58Q12.aQ
  omega

theorem price (j : Nat) :
    0<b j ∧ b j<a j ∧ 0<c j ∧ c j<a j ∧ 0<g j ∧ g j<a j := by
  unfold a b c g
  omega

theorem ax (j : Nat) :
    Path (X (a j)) 14 (8310407949893765063+33241631799575052288*j) 5 18449 "OEEEEEOEOEEOEO" := by
  have book : Path 560319851238927764501 14 8310407949893765063 5 18449 "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a j)=560319851238927764501+2241279404955710521344*j by unfold X a; omega]
  exact liftAffine (z:=136796838681378816) book (by decide) (by decide) j

theorem bx (j : Nat) :
    Path (X (b j)) 18 (8310407949893765063+33241631799575052288*j) 8 257033 "OOOEEEEEEOEOEOOOEE" := by
  have book : Path 332041393326772008599 18 8310407949893765063 8 257033 "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b j)=332041393326772008599+1328165573307087716352*j by unfold X b; omega]
  exact liftAffine (z:=5066549580791808) book (by decide) (by decide) j

theorem byp (j : Nat) :
    Path (Y (b j)) 58 (19212113318015892089+76848453272063549952*j) 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have book : Path 2988372539940948077393 58 19212113318015892089 32 124860511459462703 "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b j)=2988372539940948077393+11953490159763789447168*j by unfold Y b; omega]
  exact liftAffine (z:=41472) book (by decide) (by decide) j

theorem cx (j : Nat) :
    Path (X (c j)) 12 (19212113318015892089+76848453272063549952*j) 7 4691 "OOOEOOEOEEEO" := by
  have book : Path 35982083287879786919 12 19212113318015892089 7 4691 "OOOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (c j)=35982083287879786919+143928333151519113216*j by unfold X c; omega]
  exact liftAffine (z:=35138753210820096) book (by decide) (by decide) j

theorem cy (j : Nat) :
    Path (Y (c j)) 15 (194522647344910907393+778090589379643443264*j) 9 74365 "OEOEOOOOOEEEOEO" := by
  have book : Path 323838749590918082273 15 194522647344910907393 9 74365 "OEOEOOOOOEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (c j)=323838749590918082273+1295354998363672018944*j by unfold Y c; omega]
  exact liftAffine (z:=39531097362172608) book (by decide) (by decide) j

theorem gx (j : Nat) :
    Path (X (g j)) 0 (194522647344910907393+778090589379643443264*j) 0 0 "" := by
  have book : Path 194522647344910907393 0 194522647344910907393 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (g j)=194522647344910907393+778090589379643443264*j by unfold X g; omega]
  exact liftAffine (z:=778090589379643443264) book (by decide) (by decide) j

theorem gy (j : Nat) :
    Path (Y (g j)) 6 (738578176637708601509+2954312706550833698643*j) 3 23 "OOEOEE" := by
  have book : Path 1750703826104198166539 6 738578176637708601509 3 23 "OOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (g j)=1750703826104198166539+7002815304416790989376*j by unfold Y g; omega]
  exact liftAffine (z:=109418989131512359209) book (by decide) (by decide) j

theorem ay (j : Nat) :
    Path (Y (a j)) 62 (1477156353275417203019+5908625413101667397286*j) 38 5927484912834604697 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEE" := by
  have book : Path 5042878661150349880511 62 1477156353275417203019 38 5927484912834604697 "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a j)=5042878661150349880511+20171514644601394692096*j by unfold Y a; omega]
  exact liftAffine (z:=4374) book (by decide) (by decide) j

theorem paidB (clean : CleanOdd) (j : Nat) : Transfer (b j) := by
  exact clean _ (by unfold b; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold b at modEq; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold b at modEq; omega)
    (by unfold b; omega) (by unfold b; omega)
    (by intro z eq; unfold b Base0Corte58Q12.aQ at eq; omega)

theorem paidC (clean : CleanOdd) (j : Nat) : Transfer (c j) := by
  exact clean _ (by unfold c; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold c at modEq; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold c at modEq; omega)
    (by unfold c; omega) (by unfold c; omega)
    (by intro z eq; unfold c Base0Corte58Q12.aQ at eq; omega)

theorem paidG (clean : CleanOdd) (j : Nat) : Transfer (g j) := by
  exact clean _ (by unfold g; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold g at modEq; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold g at modEq; omega)
    (by unfold g; omega) (by unfold g; omega)
    (by intro z eq; unfold g Base0Corte58Q12.aQ at eq; omega)

end Base0Q12H2Prefix
