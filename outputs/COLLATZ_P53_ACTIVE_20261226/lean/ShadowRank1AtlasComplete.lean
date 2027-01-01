import ShadowRank1AtlasR3
namespace ShadowRank1AtlasComplete
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (BoundedClean Clean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem mono (C D a : Nat) (hc : C≤D) (rule : BoundedClean C a) : BoundedClean D a := by
  intro pay
  apply rule
  intro i cl size
  exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ hc))
theorem old (a : Nat) (h : ShadowHistoricalEvenAtlas.Covered a) : BoundedClean (2^150) a :=
  mono (2^86) (2^150) a (by decide) (ShadowHistoricalEvenAtlas.bounded a h)
theorem phase4 (i : Nat) (h : i%96=4) : BoundedClean (2^150) i := by
  have split : i%288=4 ∨ i%288=196 ∨ i%288=100 := by omega
  rcases split with h|h|h
  ·
    rw [show i=4+288*(i/288) by omega]
    exact mono (2^129) (2^150) _ (by decide) (ShadowRank1AtlasR2.row4_288 (i/288))
  ·
    rw [show i=196+288*(i/288) by omega]
    exact mono (2^113) (2^150) _ (by decide) (ShadowRank1AtlasR1.row196_288 (i/288))
  · by_cases shortcut : i%192=100
    ·
      rw [show i=100+192*(i/192) by omega]
      intro _
      exact ShadowRank1AtlasR1.row100_192 (i/192)
    · have tail : i%576=388 := by omega
      have split' : i%1728=388 ∨ i%1728=964 ∨ i%1728=1540 := by omega
      rcases split' with h|h|h
      ·
        rw [show i=388+1728*(i/1728) by omega]
        exact mono (2^111) (2^150) _ (by decide) (ShadowRank1AtlasR2.row388_1728 (i/1728))
      ·
        rw [show i=964+1728*(i/1728) by omega]
        exact mono (2^123) (2^150) _ (by decide) (ShadowRank1AtlasR3.row964_1728 (i/1728))
      ·
        rw [show i=1540+1728*(i/1728) by omega]
        exact mono (2^97) (2^150) _ (by decide) (ShadowRank1AtlasR1.row1540_1728 (i/1728))
theorem phase36 (i : Nat) (h : i%96=36) : BoundedClean (2^150) i := by
  have split : i%288=36 ∨ i%288=228 ∨ i%288=132 := by omega
  rcases split with h|h|h
  ·
    rw [show i=36+288*(i/288) by omega]
    exact mono (2^111) (2^150) _ (by decide) (ShadowRank1AtlasR2.row36_288 (i/288))
  ·
    rw [show i=228+288*(i/288) by omega]
    exact mono (2^97) (2^150) _ (by decide) (ShadowRank1AtlasR1.row228_288 (i/288))
  · by_cases shortcut : i%192=36
    ·
      rw [show i=36+192*(i/192) by omega]
      intro _
      exact ShadowRank1AtlasR1.row36_192 (i/192)
    · have tail : i%576=132 := by omega
      have split' : i%1728=132 ∨ i%1728=708 ∨ i%1728=1284 := by omega
      rcases split' with h|h|h
      ·
        exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
      ·
        exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
      ·
        rw [show i=1284+1728*(i/1728) by omega]
        exact mono (2^109) (2^150) _ (by decide) (ShadowRank1AtlasR2.row1284_1728 (i/1728))
theorem phase64 (i : Nat) (h : i%96=64) : BoundedClean (2^150) i := by
  have split : i%384=160 ∨ i%384=352 ∨ i%384=256 ∨ i%384=64 := by omega
  rcases split with h|h|h|h
  ·
    rw [show i=160+384*(i/384) by omega]
    exact mono (2^96) (2^150) _ (by decide) (ShadowRank1AtlasR1.row160_384 (i/384))
  ·
    rw [show i=352+384*(i/384) by omega]
    exact mono (2^100) (2^150) _ (by decide) (ShadowRank1AtlasR1.row352_384 (i/384))
  · exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  · have split' : i%1152=64 ∨ i%1152=448 ∨ i%1152=832 := by omega
    rcases split' with h|h|h
    ·
      rw [show i=64+1152*(i/1152) by omega]
      exact mono (2^114) (2^150) _ (by decide) (ShadowRank1AtlasR2.row64_1152 (i/1152))
    ·
      rw [show i=448+1152*(i/1152) by omega]
      exact mono (2^149) (2^150) _ (by decide) (ShadowRank1AtlasR3.row448_1152 (i/1152))
    ·
      rw [show i=832+1152*(i/1152) by omega]
      exact mono (2^115) (2^150) _ (by decide) (ShadowRank1AtlasR3.row832_1152 (i/1152))
theorem rank1 (i : Nat) (four : i%4=0) (tern : i%3≠2) : BoundedClean (2^150) i := by
  have phases : i%96=0 ∨ i%96=4 ∨ i%96=12 ∨ i%96=16 ∨ i%96=24 ∨ i%96=28 ∨ i%96=36 ∨ i%96=40 ∨ i%96=48 ∨ i%96=52 ∨ i%96=60 ∨ i%96=64 ∨ i%96=72 ∨ i%96=76 ∨ i%96=84 ∨ i%96=88 := by omega
  rcases phases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  · exact phase4 i h
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    rw [show i=16+96*(i/96) by omega]
    exact mono (2^104) (2^150) _ (by decide) (ShadowRank1AtlasR1.row16_96 (i/96))
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  · exact phase36 i h
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    rw [show i=60+96*(i/96) by omega]
    exact mono (2^102) (2^150) _ (by decide) (ShadowRank1AtlasR1.row60_96 (i/96))
  · exact phase64 i h
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
  ·
    exact old i (by unfold ShadowHistoricalEvenAtlas.Covered; omega)
def Covered (i : Nat) : Prop := ShadowHistoricalEvenAtlas.Covered i ∨ (i%4=0 ∧ i%3≠2)
theorem even (i : Nat) (h : Covered i) : i%2=0 := by
  rcases h with old|⟨four,_⟩
  · exact ShadowHistoricalEvenAtlas.even i old
  · omega
theorem bounded (i : Nat) (h : Covered i) : BoundedClean (2^150) i := by
  rcases h with h|⟨four,tern⟩
  · exact old i h
  · exact rank1 i four tern
end ShadowRank1AtlasComplete
