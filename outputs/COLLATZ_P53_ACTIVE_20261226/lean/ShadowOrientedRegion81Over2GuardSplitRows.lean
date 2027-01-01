import ShadowOrientedRegion81Over2LocalDescentRowsV2
namespace ShadowOrientedRegion81Over2GuardSplitRows
open Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root0 : Prog := ⟨3522476509429,5015306502144⟩
def target0 : Prog := ⟨595089098183,847288609443⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨9521425570925,13556617751088⟩ 16 0,
  .edge ⟨.drop ⟨352645391515,502096953744⟩,⟨1057936174547,1506290861232⟩⟩,
  .physical ⟨26748805993483,38084983750656⟩ 0 11,
  .physical ⟨1190178196366,1694577218886⟩ 14 0,
  .physical ⟨595089098183,847288609443⟩ 1 0]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root1 : Prog := ⟨664402685521,5015306502144⟩
def target1 : Prog := ⟨1346934614549,10167463313316⟩
def path1 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨9808078544343712,74037208411275264⟩ 14 12,
  .physical ⟨14367302555191,108452942008704⟩ 11 0,
  .physical ⟨14367302555190,108452942008704⟩ 5 5,
  .physical ⟨7183651277595,54226471004352⟩ 1 0,
  .physical ⟨12122411530943,91507169819844⟩ 4 0,
  .edge ⟨.drop ⟨448978204849,3389154437772⟩,⟨1346934614549,10167463313316⟩⟩,
  .physical ⟨7183651277594,54226471004352⟩ 0 4,
  .physical ⟨3591825638797,27113235502176⟩ 1 0,
  .physical ⟨2693869229098,20334926626632⟩ 2 0,
  .physical ⟨1346934614549,10167463313316⟩ 1 0]
theorem exclude1 (t : Nat) : ¬WMin (root1.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root1 target1 false path1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root2 : Prog := ⟨3172055936593,5015306502144⟩
def target2 : Prog := ⟨6430666271207,10167463313316⟩
def path2 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨46826682749981344,74037208411275264⟩ 14 12,
  .physical ⟨68593773559543,108452942008704⟩ 11 0,
  .physical ⟨68593773559542,108452942008704⟩ 5 5,
  .physical ⟨34296886779771,54226471004352⟩ 1 0,
  .physical ⟨57875996440865,91507169819844⟩ 4 0,
  .edge ⟨.drop ⟨2143555423735,3389154437772⟩,⟨6430666271207,10167463313316⟩⟩,
  .physical ⟨34296886779770,54226471004352⟩ 0 4,
  .physical ⟨17148443389885,27113235502176⟩ 1 0,
  .physical ⟨12861332542414,20334926626632⟩ 2 0,
  .physical ⟨6430666271207,10167463313316⟩ 1 0]
theorem exclude2 (t : Nat) : ¬WMin (root2.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root2 target2 false path2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem both (t : Nat) : ¬WMin (664402685521+2507653251072*t) false := by
  by_cases h : t%2=0
  · have H := exclude1 (t/2)
    change ¬WMin (664402685521+5015306502144*(t/2)) false at H
    have E : 664402685521+5015306502144*(t/2)=664402685521+2507653251072*t := by omega
    rwa [E] at H
  · have H := exclude2 (t/2)
    change ¬WMin (3172055936593+5015306502144*(t/2)) false at H
    have E : 3172055936593+5015306502144*(t/2)=664402685521+2507653251072*t := by omega
    rwa [E] at H
end ShadowOrientedRegion81Over2GuardSplitRows
