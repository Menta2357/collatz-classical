import ShadowRank2AtlasR2P2
import Base0Rank2Extension
import Base0Rank2Phase18
namespace ShadowRank2AtlasR2P3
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


theorem row378_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^173*(2*(378+1152*j)+1) → Transfer i) :
    Transfer (378+1152*j) := by
  have p0 : Transfer (504+1536*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (756+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (754+2304*j) := by
    rw [show 754+2304*j = 754+1152*(0+2*j) by omega]
    apply ShadowRank2AtlasR1P2.row754_1152 (0+2*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (8044+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (144802+442368*j) := by
    rw [show 144802+442368*j = 34+192*(754+2304*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (754+2304*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (128650+393216*j) := by
    rw [show 128650+393216*j = 394+768*(167+512*j) by omega]
    apply ShadowRank2AtlasR1P2.row394_768 (167+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (385941+1179648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (128644+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (2274+6912*j) := by
    rw [show 2274+6912*j = 66+96*(23+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (23+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (16162+49152*j) := by
    rw [show 16162+49152*j = 34+192*(84+256*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (84+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (1704+5184*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r378L0 j) (Base0Rank2Extension.r378R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r378L1 j) (Base0Rank2Extension.r378R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r378L2 j) (Base0Rank2Extension.r378R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r378L3 j) (Base0Rank2Extension.r378R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r378L4 j) (Base0Rank2Extension.r378R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r378L5 j) (Base0Rank2Extension.r378R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r378L6 j) (Base0Rank2Extension.r378R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r378L7 j) (Base0Rank2Extension.r378R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r378L8 j) (Base0Rank2Extension.r378R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r378L9 j) (Base0Rank2Extension.r378R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r378L10 j) (Base0Rank2Extension.r378R10 j) h9)
  exact transport (Base0Rank2Extension.r378L11 j) (Base0Rank2Extension.r378R11 j) h10
theorem row762_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^173*(2*(762+1152*j)+1) → Transfer i) :
    Transfer (762+1152*j) := by
  have p0 : Transfer (4066+6144*j) := by
    rw [show 4066+6144*j = 34+192*(21+32*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (21+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1524+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (1522+2304*j) := by
    rw [show 1522+2304*j = 82+288*(5+8*j) by omega]
    apply ShadowRank2AtlasR1P1.row82_288 (5+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (16236+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (292258+442368*j) := by
    rw [show 292258+442368*j = 34+192*(1522+2304*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (1522+2304*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (389602+589824*j) := by
    rw [show 389602+589824*j = 34+192*(2029+3072*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (2029+3072*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (64929+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (92448+139968*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (259716+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (4069+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (3432+5184*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r762L0 j) (Base0Rank2Extension.r762R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r762L1 j) (Base0Rank2Extension.r762R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r762L2 j) (Base0Rank2Extension.r762R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r762L3 j) (Base0Rank2Extension.r762R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r762L4 j) (Base0Rank2Extension.r762R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r762L5 j) (Base0Rank2Extension.r762R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r762L6 j) (Base0Rank2Extension.r762R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r762L7 j) (Base0Rank2Extension.r762R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r762L8 j) (Base0Rank2Extension.r762R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r762L9 j) (Base0Rank2Extension.r762R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r762L10 j) (Base0Rank2Extension.r762R10 j) h9)
  exact transport (Base0Rank2Extension.r762L11 j) (Base0Rank2Extension.r762R11 j) h10
theorem row1146_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^171*(2*(1146+1152*j)+1) → Transfer i) :
    Transfer (1146+1152*j) := by
  have p0 : Transfer (2296+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (3444+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (9178+9216*j) := by
    rw [show 9178+9216*j = 250+288*(31+32*j) by omega]
    apply ShadowRank2AtlasR1P1.row250_288 (31+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (61956+62208*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (73426+73728*j) := by
    rw [show 73426+73728*j = 274+288*(254+256*j) by omega]
    apply ShadowRank2AtlasR1P1.row274_288 (254+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (48949+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (391597+393216*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (3853909989+3869835264*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (541956091+544195584*j) := pay _ (by unfold Clean; omega) (by omega)
  have p9 : Transfer (7929850+7962624*j) := by
    rw [show 7929850+7962624*j = 58+288*(27534+27648*j) by omega]
    apply ShadowRank2AtlasR1P1.row58_288 (27534+27648*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (97897+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p11 : Transfer (5286360+5308416*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (1174732+1179648*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (12232+12288*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r1146L0 j) (Base0Rank2Extension.r1146R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r1146L1 j) (Base0Rank2Extension.r1146R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r1146L2 j) (Base0Rank2Extension.r1146R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r1146L3 j) (Base0Rank2Extension.r1146R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r1146L4 j) (Base0Rank2Extension.r1146R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r1146L5 j) (Base0Rank2Extension.r1146R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r1146L6 j) (Base0Rank2Extension.r1146R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r1146L7 j) (Base0Rank2Extension.r1146R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r1146L8 j) (Base0Rank2Extension.r1146R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r1146L9 j) (Base0Rank2Extension.r1146R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r1146L10 j) (Base0Rank2Extension.r1146R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r1146L11 j) (Base0Rank2Extension.r1146R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r1146L12 j) (Base0Rank2Extension.r1146R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r1146L13 j) (Base0Rank2Extension.r1146R13 j) h12)
  exact transport (Base0Rank2Extension.r1146L14 j) (Base0Rank2Extension.r1146R14 j) h13
theorem row210_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^168*(2*(210+384*j)+1) → Transfer i) :
    Transfer (210+384*j) := by
  have p0 : Transfer (1272+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1908+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (211+384*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (2530+4608*j) := by
    rw [show 2530+4608*j = 34+192*(13+24*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (13+24*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (948+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Phase18.r210L0 j) (Base0Rank2Phase18.r210R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Phase18.r210L1 j) (Base0Rank2Phase18.r210R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Phase18.r210L2 j) (Base0Rank2Phase18.r210R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Phase18.r210L3 j) (Base0Rank2Phase18.r210R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Phase18.r210L4 j) (Base0Rank2Phase18.r210R4 j) h3)
  exact transport (Base0Rank2Phase18.r210L5 j) (Base0Rank2Phase18.r210R5 j) h4
theorem row306_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^168*(2*(306+384*j)+1) → Transfer i) :
    Transfer (306+384*j) := by
  have p0 : Transfer (57+72*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (307+384*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1384+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (1845+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (9843+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (3682+4608*j) := by
    rw [show 3682+4608*j = 34+192*(19+24*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (19+24*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Phase18.r306L0 j) (Base0Rank2Phase18.r306R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Phase18.r306L1 j) (Base0Rank2Phase18.r306R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Phase18.r306L2 j) (Base0Rank2Phase18.r306R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Phase18.r306L3 j) (Base0Rank2Phase18.r306R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Phase18.r306L4 j) (Base0Rank2Phase18.r306R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Phase18.r306L5 j) (Base0Rank2Phase18.r306R5 j) h4)
  exact transport (Base0Rank2Phase18.r306L6 j) (Base0Rank2Phase18.r306R6 j) h5
end ShadowRank2AtlasR2P3
