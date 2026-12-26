import ShadowRankHighSix
import ShadowRankHighAtlas
namespace ShadowRankHighComplete
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem bounded (i : Nat) (high : i%8=6) (tern : i%3≠2) : BoundedClean (2^212) i := by
  have split : i%96=6 ∨ i%96=22 ∨ i%96=30 ∨ i%96=46 ∨ i%96=54 ∨ i%96=70 ∨ i%96=78 ∨ i%96=94 := by omega
  rcases split with h|h|h|h|h|h|h|h
  · rw [show i=6+96*(i/96) by omega]
    apply ShadowRank1AtlasComplete.mono (2^204) (2^212) _ (by decide)
    intro pay
    apply ShadowRankHighSix.transfer
    intro k cl bound
    exact pay k cl (by simpa [Base0Exterior6.a] using bound)
  · rw [show i=22+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^205) (2^212) _ (by decide) (ShadowRankHighAtlas.row22 (i/96))
  · rw [show i=30+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^208) (2^212) _ (by decide) (ShadowRankHighAtlas.row30 (i/96))
  · rw [show i=46+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^206) (2^212) _ (by decide) (ShadowRankHighAtlas.row46 (i/96))
  · rw [show i=54+96*(i/96) by omega]
    exact ShadowRankHighAtlas.row54 (i/96)
  · rw [show i=70+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^205) (2^212) _ (by decide) (ShadowRankHighAtlas.row70 (i/96))
  · rw [show i=78+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^202) (2^212) _ (by decide) (ShadowRankHighAtlas.row78 (i/96))
  · rw [show i=94+96*(i/96) by omega]
    exact ShadowRank1AtlasComplete.mono (2^210) (2^212) _ (by decide) (ShadowRankHighAtlas.row94 (i/96))
end ShadowRankHighComplete
