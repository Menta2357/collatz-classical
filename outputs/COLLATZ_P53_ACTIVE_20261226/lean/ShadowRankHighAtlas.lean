import ShadowRank2AtlasComplete
import Base0RankStage1
import Base0RankStage2
import CollatzResidualBase0Full70
namespace ShadowRankHighAtlas
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)


theorem row30 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^208*(2*(30+96*j)+1) → Transfer i) :
    Transfer (30+96*j) := by
  have p0 : Transfer (994+3072*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (372+1152*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (61+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (5922+18432*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (832+2592*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (63114+196608*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (17749+55296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (63108+196608*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (738+2304*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0RankStage1.r30L0 j) (Base0RankStage1.r30R0 j) hx)
  have h1 := p1 (transport (Base0RankStage1.r30L1 j) (Base0RankStage1.r30R1 j) h0)
  have h2 := p2 (transport (Base0RankStage1.r30L2 j) (Base0RankStage1.r30R2 j) h1)
  have h3 := p3 (transport (Base0RankStage1.r30L3 j) (Base0RankStage1.r30R3 j) h2)
  have h4 := p4 (transport (Base0RankStage1.r30L4 j) (Base0RankStage1.r30R4 j) h3)
  have h5 := p5 (transport (Base0RankStage1.r30L5 j) (Base0RankStage1.r30R5 j) h4)
  have h6 := p6 (transport (Base0RankStage1.r30L6 j) (Base0RankStage1.r30R6 j) h5)
  have h7 := p7 (transport (Base0RankStage1.r30L7 j) (Base0RankStage1.r30R7 j) h6)
  have h8 := p8 (transport (Base0RankStage1.r30L8 j) (Base0RankStage1.r30R8 j) h7)
  exact transport (Base0RankStage1.r30L9 j) (Base0RankStage1.r30R9 j) h8
theorem row46 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^206*(2*(46+96*j)+1) → Transfer i) :
    Transfer (46+96*j) := by
  have p0 : Transfer (1506+3072*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1128+2304*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (36106+73728*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (18052+36864*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (1122+2304*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0RankStage1.r46L0 j) (Base0RankStage1.r46R0 j) hx)
  have h1 := p1 (transport (Base0RankStage1.r46L1 j) (Base0RankStage1.r46R1 j) h0)
  have h2 := p2 (transport (Base0RankStage1.r46L2 j) (Base0RankStage1.r46R2 j) h1)
  have h3 := p3 (transport (Base0RankStage1.r46L3 j) (Base0RankStage1.r46R3 j) h2)
  have h4 := p4 (transport (Base0RankStage1.r46L4 j) (Base0RankStage1.r46R4 j) h3)
  exact transport (Base0RankStage1.r46L5 j) (Base0RankStage1.r46R5 j) h4
theorem row78 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^202*(2*(78+96*j)+1) → Transfer i) :
    Transfer (78+96*j) := by
  have p0 : Transfer (2530+3072*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1896+2304*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (5056+6144*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (1890+2304*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0RankStage1.r78L0 j) (Base0RankStage1.r78R0 j) hx)
  have h1 := p1 (transport (Base0RankStage1.r78L1 j) (Base0RankStage1.r78R1 j) h0)
  have h2 := p2 (transport (Base0RankStage1.r78L2 j) (Base0RankStage1.r78R2 j) h1)
  have h3 := p3 (transport (Base0RankStage1.r78L3 j) (Base0RankStage1.r78R3 j) h2)
  exact transport (Base0RankStage1.r78L4 j) (Base0RankStage1.r78R4 j) h3
theorem row94 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^210*(2*(94+96*j)+1) → Transfer i) :
    Transfer (94+96*j) := by
  have p0 : Transfer (378+384*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (54549+55296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1551627+1572864*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (775812+786432*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (61410+62208*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (776322+786432*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (40936+41472*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (48516+49152*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0RankStage1.r94L0 j) (Base0RankStage1.r94R0 j) hx)
  have h1 := p1 (transport (Base0RankStage1.r94L1 j) (Base0RankStage1.r94R1 j) h0)
  have h2 := p2 (transport (Base0RankStage1.r94L2 j) (Base0RankStage1.r94R2 j) h1)
  have h3 := p3 (transport (Base0RankStage1.r94L3 j) (Base0RankStage1.r94R3 j) h2)
  have h4 := p4 (transport (Base0RankStage1.r94L4 j) (Base0RankStage1.r94R4 j) h3)
  have h5 := p5 (transport (Base0RankStage1.r94L5 j) (Base0RankStage1.r94R5 j) h4)
  have h6 := p6 (transport (Base0RankStage1.r94L6 j) (Base0RankStage1.r94R6 j) h5)
  have h7 := p7 (transport (Base0RankStage1.r94L7 j) (Base0RankStage1.r94R7 j) h6)
  exact transport (Base0RankStage1.r94L8 j) (Base0RankStage1.r94R8 j) h7
theorem row22 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^205*(2*(22+96*j)+1) → Transfer i) :
    Transfer (22+96*j) := by
  have p0 : Transfer (738+3072*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1474+6144*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (5866+24576*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (29700+124416*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (2932+12288*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (546+2304*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0RankStage2.e22_0_left j) (Base0RankStage2.e22_0_right j) hx)
  have h1 := p1 (transport (Base0RankStage2.e22_1_left j) (Base0RankStage2.e22_1_right j) h0)
  have h2 := p2 (transport (Base0RankStage2.e22_2_left j) (Base0RankStage2.e22_2_right j) h1)
  have h3 := p3 (transport (Base0RankStage2.e22_3_left j) (Base0RankStage2.e22_3_right j) h2)
  have h4 := p4 (transport (Base0RankStage2.e22_4_left j) (Base0RankStage2.e22_4_right j) h3)
  have h5 := p5 (transport (Base0RankStage2.e22_5_left j) (Base0RankStage2.e22_5_right j) h4)
  exact transport (Base0RankStage2.e22_6_left j) (Base0RankStage2.e22_6_right j) h5
theorem row54 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^212*(2*(54+96*j)+1) → Transfer i) :
    Transfer (54+96*j) := by
  have p0 : Transfer (1762+3072*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (3522+6144*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2634+4608*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (1755+3072*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (84234+147456*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (5262+9216*j) := by
    rw [show 5262+9216*j = 78+96*(54+96*j) by omega]
    apply row78 (54+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (17760+31104*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (2273322+3981312*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (112260+196608*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (1314+2304*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0RankStage2.e54_0_left j) (Base0RankStage2.e54_0_right j) hx)
  have h1 := p1 (transport (Base0RankStage2.e54_1_left j) (Base0RankStage2.e54_1_right j) h0)
  have h2 := p2 (transport (Base0RankStage2.e54_2_left j) (Base0RankStage2.e54_2_right j) h1)
  have h3 := p3 (transport (Base0RankStage2.e54_3_left j) (Base0RankStage2.e54_3_right j) h2)
  have h4 := p4 (transport (Base0RankStage2.e54_4_left j) (Base0RankStage2.e54_4_right j) h3)
  have h5 := p5 (transport (Base0RankStage2.e54_5_left j) (Base0RankStage2.e54_5_right j) h4)
  have h6 := p6 (transport (Base0RankStage2.e54_6_left j) (Base0RankStage2.e54_6_right j) h5)
  have h7 := p7 (transport (Base0RankStage2.e54_7_left j) (Base0RankStage2.e54_7_right j) h6)
  have h8 := p8 (transport (Base0RankStage2.e54_8_left j) (Base0RankStage2.e54_8_right j) h7)
  have h9 := p9 (transport (Base0RankStage2.e54_9_left j) (Base0RankStage2.e54_9_right j) h8)
  exact transport (Base0RankStage2.e54_10_left j) (Base0RankStage2.e54_10_right j) h9
theorem row70 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^205*(2*(70+96*j)+1) → Transfer i) :
    Transfer (70+96*j) := by
  have p0 : Transfer (2274+3072*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (4546+6144*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (18154+24576*j) := by
    apply ShadowRank2AtlasComplete.bounded _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (91908+124416*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (9076+12288*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (424+576*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (CollatzResidualBase0Full70.aX j) (CollatzResidualBase0Full70.u1X j) hx)
  have h1 := p1 (transport (CollatzResidualBase0Full70.u1Y j) (CollatzResidualBase0Full70.u2X j) h0)
  have h2 := p2 (transport (CollatzResidualBase0Full70.u2Y j) (CollatzResidualBase0Full70.u3X j) h1)
  have h3 := p3 (transport (CollatzResidualBase0Full70.u3Y j) (CollatzResidualBase0Full70.u4X j) h2)
  have h4 := p4 (transport (CollatzResidualBase0Full70.u4Y j) (CollatzResidualBase0Full70.u5X j) h3)
  have h5 := p5 (transport (CollatzResidualBase0Full70.u5Y j) (CollatzResidualBase0Full70.u6X j) h4)
  exact transport (CollatzResidualBase0Full70.u6Y j) (CollatzResidualBase0Full70.aY j) h5
end ShadowRankHighAtlas
