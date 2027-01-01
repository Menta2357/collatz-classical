import ShadowOrientedRegionCompensatedInverse
namespace ShadowOrientedRegionGeneratedPairsRows
open Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root0 : Prog := ⟨855352109055,2507653251072⟩
def target0 : Prog := ⟨213838027264,626913312768⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨12990660156286,38084983750656⟩ 13 9,
  .physical ⟨2402964498415,7044820107264⟩ 1 16,
  .physical ⟨2135968443035,6262062317568⟩ 0 3,
  .physical ⟨1423978962023,4174708211712⟩ 0 1,
  .edge ⟨.lift ⟨474659654007,1391569403904⟩,⟨12815810658209,37572373905408⟩⟩,
  .physical ⟨9611857993657,28179280429056⟩ 2 0,
  .physical ⟨7208893495243,21134460321792⟩ 2 0,
  .physical ⟨8110005182149,23776267862016⟩ 3 0,
  .physical ⟨213838027264,626913312768⟩ 10 0]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root1 : Prog := ⟨708059227253,2507653251072⟩
def target1 : Prog := ⟨1435438933529,5083731656658⟩
def path1 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨22657895272118,80244904034304⟩ 0 5,
  .physical ⟨13426900901995,47552535724032⟩ 0 4,
  .physical ⟨17902534535993,63403380965376⟩ 0 2,
  .edge ⟨.lift ⟨5967511511997,21134460321792⟩,⟨161122810823939,570630428688384⟩⟩,
  .physical ⟨181263162176932,641959232274432⟩ 3 0,
  .physical ⟨43014598055660,152339935002624⟩ 10 0,
  .physical ⟨1435438933529,5083731656658⟩ 16 0]
theorem exclude1 (t : Nat) : ¬WMin (root1.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root1 target1 false path1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root2 : Prog := ⟨1567453684593,2507653251072⟩
def target2 : Prog := ⟨1588838870228,2541865828329⟩
def path2 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨37618888430249,60183678025728⟩ 0 3,
  .edge ⟨.lift ⟨12539629476749,20061226008576⟩,⟨338569995872243,541653102231552⟩⟩,
  .physical ⟨142834217008603,228509902503936⟩ 6 0,
  .physical ⟨14299549832054,22876792454961⟩ 16 0,
  .edge ⟨.drop ⟨529612956742,847288609443⟩,⟨1588838870228,2541865828329⟩⟩]
theorem exclude2 (t : Nat) : ¬WMin (root2.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root2 target2 false path2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
end ShadowOrientedRegionGeneratedPairsRows
