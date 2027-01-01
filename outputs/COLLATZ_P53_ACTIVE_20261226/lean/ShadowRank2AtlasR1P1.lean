import ShadowRank1AtlasComplete
import Base0Rank2Extension
namespace ShadowRank2AtlasR1P1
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

theorem row66_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^162*(2*(66+96*j)+1) → Transfer i) :
    Transfer (66+96*j) := by
  have p0 : Transfer (16+24*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (267+384*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1204+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (17128+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (34251+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (154132+221184*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (38532+55296*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (2136+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (3204+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r66L0 j) (Base0Rank2Partial.r66R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r66L1 j) (Base0Rank2Partial.r66R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r66L2 j) (Base0Rank2Partial.r66R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r66L3 j) (Base0Rank2Partial.r66R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r66L4 j) (Base0Rank2Partial.r66R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r66L5 j) (Base0Rank2Partial.r66R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r66L6 j) (Base0Rank2Partial.r66R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r66L7 j) (Base0Rank2Partial.r66R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r66L8 j) (Base0Rank2Partial.r66R8 j) h7)
  exact transport (Base0Rank2Partial.r66L9 j) (Base0Rank2Partial.r66R9 j) h8
theorem row34_192 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^164*(2*(34+192*j)+1) → Transfer i) :
    Transfer (34+192*j) := by
  have p0 : Transfer (568+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (4549+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (491380+2654208*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (283+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (4539+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (9049+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (211+1152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (139+768*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (628+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (556+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (8904+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (8452+46656*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (1668+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r34L0 j) (Base0Rank2Partial.r34R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r34L1 j) (Base0Rank2Partial.r34R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r34L2 j) (Base0Rank2Partial.r34R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r34L3 j) (Base0Rank2Partial.r34R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r34L4 j) (Base0Rank2Partial.r34R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r34L5 j) (Base0Rank2Partial.r34R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r34L6 j) (Base0Rank2Partial.r34R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r34L7 j) (Base0Rank2Partial.r34R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r34L8 j) (Base0Rank2Partial.r34R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Partial.r34L9 j) (Base0Rank2Partial.r34R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Partial.r34L10 j) (Base0Rank2Partial.r34R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Partial.r34L11 j) (Base0Rank2Partial.r34R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Partial.r34L12 j) (Base0Rank2Partial.r34R12 j) h11)
  exact transport (Base0Rank2Partial.r34L13 j) (Base0Rank2Partial.r34R13 j) h12
theorem row58_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^158*(2*(58+288*j)+1) → Transfer i) :
    Transfer (58+288*j) := by
  have p0 : Transfer (160+768*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (3861+18432*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (723+3456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (360+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (960+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (19+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (472+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (708+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (313+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  have p9 : Transfer (7528+36864*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r58L0 j) (Base0Rank2Partial.r58R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r58L1 j) (Base0Rank2Partial.r58R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r58L2 j) (Base0Rank2Partial.r58R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r58L3 j) (Base0Rank2Partial.r58R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r58L4 j) (Base0Rank2Partial.r58R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r58L5 j) (Base0Rank2Partial.r58R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r58L6 j) (Base0Rank2Partial.r58R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r58L7 j) (Base0Rank2Partial.r58R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r58L8 j) (Base0Rank2Partial.r58R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Partial.r58L9 j) (Base0Rank2Partial.r58R9 j) h8)
  exact transport (Base0Rank2Partial.r58L10 j) (Base0Rank2Partial.r58R10 j) h9
theorem row154_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^163*(2*(154+288*j)+1) → Transfer i) :
    Transfer (154+288*j) := by
  have p0 : Transfer (312+576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (960984+1769472*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (80076+147456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (832+1536*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (936+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (2496+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (51+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (1240+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (1860+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (825+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (19816+36864*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r154L0 j) (Base0Rank2Partial.r154R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r154L1 j) (Base0Rank2Partial.r154R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r154L2 j) (Base0Rank2Partial.r154R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r154L3 j) (Base0Rank2Partial.r154R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r154L4 j) (Base0Rank2Partial.r154R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r154L5 j) (Base0Rank2Partial.r154R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r154L6 j) (Base0Rank2Partial.r154R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r154L7 j) (Base0Rank2Partial.r154R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r154L8 j) (Base0Rank2Partial.r154R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Partial.r154L9 j) (Base0Rank2Partial.r154R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Partial.r154L10 j) (Base0Rank2Partial.r154R10 j) h9)
  exact transport (Base0Rank2Partial.r154L11 j) (Base0Rank2Partial.r154R11 j) h10
theorem row250_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^161*(2*(250+288*j)+1) → Transfer i) :
    Transfer (250+288*j) := by
  have p0 : Transfer (672+768*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1344+1536*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (1512+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (4032+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (2680+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (21445+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (16083+18432*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (8040+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (24121+27648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p9 : Transfer (36181+41472*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (128644+147456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (2008+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (3012+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (501+576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (171256+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (256884+294912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (1504+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r250L0 j) (Base0Rank2Partial.r250R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r250L1 j) (Base0Rank2Partial.r250R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r250L2 j) (Base0Rank2Partial.r250R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r250L3 j) (Base0Rank2Partial.r250R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r250L4 j) (Base0Rank2Partial.r250R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r250L5 j) (Base0Rank2Partial.r250R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r250L6 j) (Base0Rank2Partial.r250R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r250L7 j) (Base0Rank2Partial.r250R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r250L8 j) (Base0Rank2Partial.r250R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Partial.r250L9 j) (Base0Rank2Partial.r250R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Partial.r250L10 j) (Base0Rank2Partial.r250R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Partial.r250L11 j) (Base0Rank2Partial.r250R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Partial.r250L12 j) (Base0Rank2Partial.r250R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Partial.r250L13 j) (Base0Rank2Partial.r250R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Partial.r250L14 j) (Base0Rank2Partial.r250R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Partial.r250L15 j) (Base0Rank2Partial.r250R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Partial.r250L16 j) (Base0Rank2Partial.r250R16 j) h15)
  exact transport (Base0Rank2Partial.r250L17 j) (Base0Rank2Partial.r250R17 j) h16
theorem row82_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^160*(2*(82+288*j)+1) → Transfer i) :
    Transfer (82+288*j) := by
  have p0 : Transfer (27+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (3544+12288*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (5316+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (2656+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (28332+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (56632+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (63711+221184*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (14152+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (31840+110592*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (3531+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (15892+55296*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (3972+13824*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r82L0 j) (Base0Rank2Partial.r82R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r82L1 j) (Base0Rank2Partial.r82R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r82L2 j) (Base0Rank2Partial.r82R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r82L3 j) (Base0Rank2Partial.r82R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r82L4 j) (Base0Rank2Partial.r82R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r82L5 j) (Base0Rank2Partial.r82R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r82L6 j) (Base0Rank2Partial.r82R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r82L7 j) (Base0Rank2Partial.r82R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r82L8 j) (Base0Rank2Partial.r82R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Partial.r82L9 j) (Base0Rank2Partial.r82R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Partial.r82L10 j) (Base0Rank2Partial.r82R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Partial.r82L11 j) (Base0Rank2Partial.r82R11 j) h10)
  exact transport (Base0Rank2Partial.r82L12 j) (Base0Rank2Partial.r82R12 j) h11
theorem row274_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^159*(2*(274+288*j)+1) → Transfer i) :
    Transfer (274+288*j) := by
  have p0 : Transfer (91+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (11736+12288*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (17604+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (8800+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (93868+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (2932+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (1465+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r274L0 j) (Base0Rank2Partial.r274R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r274L1 j) (Base0Rank2Partial.r274R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r274L2 j) (Base0Rank2Partial.r274R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r274L3 j) (Base0Rank2Partial.r274R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r274L4 j) (Base0Rank2Partial.r274R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r274L5 j) (Base0Rank2Partial.r274R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r274L6 j) (Base0Rank2Partial.r274R6 j) h5)
  exact transport (Base0Rank2Partial.r274L7 j) (Base0Rank2Partial.r274R7 j) h6
end ShadowRank2AtlasR1P1
