import ShadowOrientedPrice43Discount
namespace ShadowOrientedPrice43DiscountAtlasV2
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
open ShadowOrientedPrice43Discount
open ShadowOrientedAtlasCount (covered coverSound)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def atlasCovered (a : Nat) (r : Bool) : Bool :=
  ShadowOrientedAtlas8192Count.combined a r ||
    covered ShadowOrientedAtlas1024Macros.atlas 1024 a r

theorem periodic (a : Nat) (r : Bool) :
    atlasCovered (a%8192) r=atlasCovered a r := by
  simp only [atlasCovered,ShadowOrientedAtlas8192Count.combined,ShadowOrientedAtlasCount.combined,covered,
    Nat.mod_mod_of_dvd a (by decide : 128∣8192),
    Nat.mod_mod_of_dvd a (by decide : 1024∣8192),
    Nat.mod_mod_of_dvd a (by decide : 8192∣8192)]

theorem noDiscountedCell : atlasCovered 5460 true=false := by decide +kernel

theorem physicalAtlas {a r} (h : atlasCovered a r=true) : ¬Minimal a r := by
  unfold atlasCovered at h
  cases E : ShadowOrientedAtlas8192Count.combined a r with
  | true => exact ShadowOrientedAtlas8192Count.exclude E
  | false =>
    rw [E,Bool.false_or] at h
    exact coverSound ShadowOrientedAtlas1024Macros.atlasOK h

/-- All previously certified physical dyadic cells survive. Their
certificates are not rebuilt and their prices are not changed. -/
theorem retain {a r} (h : atlasCovered a r=true) : ¬WMin a r := by
  have P := physicalAtlas h
  cases r
  · exact forwardPhysical P
  · apply reversePhysical _ P
    intro E
    have H := periodic a true
    rw [E,noDiscountedCell,h] at H
    contradiction
end ShadowOrientedPrice43DiscountAtlasV2
