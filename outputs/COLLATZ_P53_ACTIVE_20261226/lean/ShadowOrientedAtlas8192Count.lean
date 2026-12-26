import ShadowOrientedAtlas8192J
namespace ShadowOrientedAtlas8192Count
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
open ShadowOrientedAtlasCount (covered coverSound directCount reverseCount)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def extra1024 := ShadowOrientedAtlas1024Minus.atlas ++ ShadowOrientedAtlas1024Mixed.atlas ++
  ShadowOrientedAtlas1024Phase1.atlas

def atlas8192 := ShadowOrientedAtlas8192A.atlas ++ ShadowOrientedAtlas8192B.atlas ++
  ShadowOrientedAtlas8192C.atlas ++ ShadowOrientedAtlas8192D.atlas ++
  ShadowOrientedAtlas8192E.atlas ++ ShadowOrientedAtlas8192F.atlas ++
  ShadowOrientedAtlas8192G.atlas ++ ShadowOrientedAtlas8192H.atlas ++
  ShadowOrientedAtlas8192I.atlas ++ ShadowOrientedAtlas8192J.atlas

theorem extraOK : extra1024.all valid=true := by
  simp only [extra1024,List.all_append,ShadowOrientedAtlas1024Minus.atlasOK,
    ShadowOrientedAtlas1024Mixed.atlasOK,ShadowOrientedAtlas1024Phase1.atlasOK,Bool.and_self]

theorem atlasOK : atlas8192.all valid=true := by
  simp only [atlas8192,List.all_append,ShadowOrientedAtlas8192A.atlasOK,
    ShadowOrientedAtlas8192B.atlasOK,ShadowOrientedAtlas8192C.atlasOK,
    ShadowOrientedAtlas8192D.atlasOK,ShadowOrientedAtlas8192E.atlasOK,
    ShadowOrientedAtlas8192F.atlasOK,ShadowOrientedAtlas8192G.atlasOK,
    ShadowOrientedAtlas8192H.atlasOK,ShadowOrientedAtlas8192I.atlasOK,
    ShadowOrientedAtlas8192J.atlasOK,Bool.and_self]

def combined (a : Nat) (rev : Bool) : Bool :=
  ShadowOrientedAtlasCount.combined a rev || (covered extra1024 1024 a rev || covered atlas8192 8192 a rev)

theorem exclude {a : Nat} {rev : Bool} (h : combined a rev=true) : ¬Minimal a rev := by
  unfold combined at h
  cases e : ShadowOrientedAtlasCount.combined a rev with
  | true => exact ShadowOrientedAtlasCount.exclude e
  | false =>
    rw [e,Bool.false_or] at h
    cases f : covered extra1024 1024 a rev with
    | true => exact coverSound extraOK f
    | false => rw [f,Bool.false_or] at h; exact coverSound atlasOK h

theorem extraCounts : directCount extra1024=44 ∧ reverseCount extra1024=20 := by decide +kernel
theorem atlasCounts : directCount atlas8192=711 ∧ reverseCount atlas8192=1150 := by decide +kernel
end ShadowOrientedAtlas8192Count
