import ShadowRank2AtlasR3P1
import Base0Rank2Extension
import Base0Rank2Last
namespace ShadowRank2AtlasR4P1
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


theorem row10_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^180*(2*(10+768*j)+1) → Transfer i) :
    Transfer (10+768*j) := by
  have p0 : Transfer (1+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (82+4608*j) := by
    rw [show 82+4608*j = 82+288*(0+16*j) by omega]
    apply ShadowRank2AtlasR1P1.row82_288 (0+16*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (1314+73728*j) := by
    rw [show 1314+73728*j = 66+96*(13+768*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (13+768*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (24+1536*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (6346+393216*j) := by
    rw [show 6346+393216*j = 202+768*(8+512*j) by omega]
    apply ShadowRank2AtlasR2P1.row202_768 (8+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (3168+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (1570+98304*j) := by
    rw [show 1570+98304*j = 34+192*(8+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (8+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (162+10368*j) := by
    rw [show 162+10368*j = 66+96*(1+108*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (1+108*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (378+24576*j) := by
    rw [show 378+24576*j = 90+96*(3+256*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (3+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (3408+221184*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (17256+1119744*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (40903+2654208*j) := pay _ (by unfold Clean; omega) (by omega)
  have p12 : Transfer (163554+10616832*j) := by
    rw [show 163554+10616832*j = 66+96*(1703+110592*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (1703+110592*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (4539+294912*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (370+24576*j) := by
    rw [show 370+24576*j = 82+96*(3+256*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (3+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (21+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r10L0 j) (Base0Rank2Extension.r10R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r10L1 j) (Base0Rank2Extension.r10R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r10L2 j) (Base0Rank2Extension.r10R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r10L3 j) (Base0Rank2Extension.r10R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r10L4 j) (Base0Rank2Extension.r10R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r10L5 j) (Base0Rank2Extension.r10R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r10L6 j) (Base0Rank2Extension.r10R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r10L7 j) (Base0Rank2Extension.r10R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r10L8 j) (Base0Rank2Extension.r10R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r10L9 j) (Base0Rank2Extension.r10R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r10L10 j) (Base0Rank2Extension.r10R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r10L11 j) (Base0Rank2Extension.r10R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r10L12 j) (Base0Rank2Extension.r10R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r10L13 j) (Base0Rank2Extension.r10R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r10L14 j) (Base0Rank2Extension.r10R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r10L15 j) (Base0Rank2Extension.r10R15 j) h14)
  exact transport (Base0Rank2Extension.r10L16 j) (Base0Rank2Extension.r10R16 j) h15
theorem row586_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^180*(2*(586+768*j)+1) → Transfer i) :
    Transfer (586+768*j) := by
  have p0 : Transfer (4714+6144*j) := by
    rw [show 4714+6144*j = 106+768*(6+8*j) by omega]
    apply ShadowRank2AtlasR2P1.row106_768 (6+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (42432+55296*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (18850+24576*j) := by
    rw [show 18850+24576*j = 34+192*(98+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (98+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (37698+49152*j) := by
    rw [show 37698+49152*j = 66+96*(392+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (392+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (47712+62208*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (75396+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (588+768*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (56506+73728*j) := by
    rw [show 56506+73728*j = 58+288*(196+256*j) by omega]
    apply ShadowRank2AtlasR1P1.row58_288 (196+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (3972+5184*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (4704+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (1984+2592*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (18810+24576*j) := by
    rw [show 18810+24576*j = 90+96*(195+256*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (195+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (190459+248832*j) := pay _ (by unfold Clean; omega) (by omega)
  have p13 : Transfer (4701+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (18802+24576*j) := by
    rw [show 18802+24576*j = 82+96*(195+256*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (195+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (150418+196608*j) := by
    rw [show 150418+196608*j = 82+96*(1566+2048*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (1566+2048*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (2643+3456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p17 : Transfer (1320+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p18 : Transfer (3520+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r586L0 j) (Base0Rank2Extension.r586R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r586L1 j) (Base0Rank2Extension.r586R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r586L2 j) (Base0Rank2Extension.r586R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r586L3 j) (Base0Rank2Extension.r586R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r586L4 j) (Base0Rank2Extension.r586R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r586L5 j) (Base0Rank2Extension.r586R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r586L6 j) (Base0Rank2Extension.r586R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r586L7 j) (Base0Rank2Extension.r586R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r586L8 j) (Base0Rank2Extension.r586R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r586L9 j) (Base0Rank2Extension.r586R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r586L10 j) (Base0Rank2Extension.r586R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r586L11 j) (Base0Rank2Extension.r586R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r586L12 j) (Base0Rank2Extension.r586R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r586L13 j) (Base0Rank2Extension.r586R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r586L14 j) (Base0Rank2Extension.r586R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r586L15 j) (Base0Rank2Extension.r586R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Extension.r586L16 j) (Base0Rank2Extension.r586R16 j) h15)
  have h17 := p17 (transport (Base0Rank2Extension.r586L17 j) (Base0Rank2Extension.r586R17 j) h16)
  have h18 := p18 (transport (Base0Rank2Extension.r586L18 j) (Base0Rank2Extension.r586R18 j) h17)
  exact transport (Base0Rank2Extension.r586L19 j) (Base0Rank2Extension.r586R19 j) h18
theorem row1834_2304 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^181*(2*(1834+2304*j)+1) → Transfer i) :
    Transfer (1834+2304*j) := by
  have p0 : Transfer (76+96*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (19642+24576*j) := by
    rw [show 19642+24576*j = 58+96*(204+256*j) by omega]
    apply ShadowRank2AtlasR2P1.row58_96 (204+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (14722+18432*j) := by
    rw [show 14722+18432*j = 34+96*(153+192*j) by omega]
    apply ShadowRank2AtlasR2P1.row34_96 (153+192*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (117781+147456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (942210+1179648*j) := by
    rw [show 942210+1179648*j = 66+96*(9814+12288*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (9814+12288*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (176661+221184*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (44164+55296*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (19627+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (156954+196608*j) := by
    rw [show 156954+196608*j = 90+96*(1634+2048*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (1634+2048*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (176571+221184*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (49656+62208*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (78468+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (1378+1728*j) := by
    rw [show 1378+1728*j = 34+192*(7+9*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (7+9*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (3672+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p14 : Transfer (5508+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (9786+12288*j) := by
    rw [show 9786+12288*j = 90+96*(101+128*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (101+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (24772+31104*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p17 : Transfer (8256+10368*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r1834L0 j) (Base0Rank2Extension.r1834R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r1834L1 j) (Base0Rank2Extension.r1834R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r1834L2 j) (Base0Rank2Extension.r1834R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r1834L3 j) (Base0Rank2Extension.r1834R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r1834L4 j) (Base0Rank2Extension.r1834R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r1834L5 j) (Base0Rank2Extension.r1834R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r1834L6 j) (Base0Rank2Extension.r1834R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r1834L7 j) (Base0Rank2Extension.r1834R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r1834L8 j) (Base0Rank2Extension.r1834R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r1834L9 j) (Base0Rank2Extension.r1834R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r1834L10 j) (Base0Rank2Extension.r1834R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r1834L11 j) (Base0Rank2Extension.r1834R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r1834L12 j) (Base0Rank2Extension.r1834R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r1834L13 j) (Base0Rank2Extension.r1834R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r1834L14 j) (Base0Rank2Extension.r1834R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r1834L15 j) (Base0Rank2Extension.r1834R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Extension.r1834L16 j) (Base0Rank2Extension.r1834R16 j) h15)
  have h17 := p17 (transport (Base0Rank2Extension.r1834L17 j) (Base0Rank2Extension.r1834R17 j) h16)
  exact transport (Base0Rank2Extension.r1834L18 j) (Base0Rank2Extension.r1834R18 j) h17
theorem row2218_6144 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^176*(2*(2218+6144*j)+1) → Transfer i) :
    Transfer (2218+6144*j) := by
  have p0 : Transfer (138+384*j) := by
    rw [show 138+384*j = 138+384*(0+1*j) by omega]
    apply ShadowRank2AtlasR3P1.row138_384 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1248+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2496+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (71008+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r2218L0 j) (Base0Rank2Last.r2218R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r2218L1 j) (Base0Rank2Last.r2218R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r2218L2 j) (Base0Rank2Last.r2218R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r2218L3 j) (Base0Rank2Last.r2218R3 j) h2)
  exact transport (Base0Rank2Last.r2218L4 j) (Base0Rank2Last.r2218R4 j) h3
theorem row3754_6144 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^163*(2*(3754+6144*j)+1) → Transfer i) :
    Transfer (3754+6144*j) := by
  have p0 : Transfer (234+384*j) := by
    rw [show 234+384*j = 234+384*(0+1*j) by omega]
    apply ShadowRank2AtlasR3P1.row234_384 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2112+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (30040+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (9504+15552*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r3754L0 j) (Base0Rank2Last.r3754R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r3754L1 j) (Base0Rank2Last.r3754R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r3754L2 j) (Base0Rank2Last.r3754R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r3754L3 j) (Base0Rank2Last.r3754R3 j) h2)
  exact transport (Base0Rank2Last.r3754L4 j) (Base0Rank2Last.r3754R4 j) h3
theorem row5290_6144 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^162*(2*(5290+6144*j)+1) → Transfer i) :
    Transfer (5290+6144*j) := by
  have p0 : Transfer (330+384*j) := by
    rw [show 330+384*j = 330+384*(0+1*j) by omega]
    apply ShadowRank2AtlasR3P1.row330_384 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2976+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (5952+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (10581+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r5290L0 j) (Base0Rank2Last.r5290R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r5290L1 j) (Base0Rank2Last.r5290R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r5290L2 j) (Base0Rank2Last.r5290R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r5290L3 j) (Base0Rank2Last.r5290R3 j) h2)
  exact transport (Base0Rank2Last.r5290L4 j) (Base0Rank2Last.r5290R4 j) h3
theorem row810_4608 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^170*(2*(810+4608*j)+1) → Transfer i) :
    Transfer (810+4608*j) := by
  have p0 : Transfer (546+3072*j) := by
    rw [show 546+3072*j = 66+96*(5+32*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (5+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (544+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (1632+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (3672+20736*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (5508+31104*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (34786+196608*j) := by
    rw [show 34786+196608*j = 34+192*(181+1024*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (181+1024*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (13044+73728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (52170+294912*j) := by
    rw [show 52170+294912*j = 330+384*(135+768*j) by omega]
    apply ShadowRank2AtlasR3P1.row330_384 (135+768*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (6514+36864*j) := by
    rw [show 6514+36864*j = 754+1152*(5+32*j) by omega]
    apply ShadowRank2AtlasR1P2.row754_1152 (5+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (1624+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (2436+13824*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (17314+98304*j) := by
    rw [show 17314+98304*j = 34+192*(90+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (90+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (1216+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (3243+18432*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r810L0 j) (Base0Rank2Last.r810R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r810L1 j) (Base0Rank2Last.r810R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r810L2 j) (Base0Rank2Last.r810R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r810L3 j) (Base0Rank2Last.r810R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r810L4 j) (Base0Rank2Last.r810R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r810L5 j) (Base0Rank2Last.r810R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r810L6 j) (Base0Rank2Last.r810R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r810L7 j) (Base0Rank2Last.r810R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r810L8 j) (Base0Rank2Last.r810R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r810L9 j) (Base0Rank2Last.r810R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Last.r810L10 j) (Base0Rank2Last.r810R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Last.r810L11 j) (Base0Rank2Last.r810R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Last.r810L12 j) (Base0Rank2Last.r810R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Last.r810L13 j) (Base0Rank2Last.r810R13 j) h12)
  exact transport (Base0Rank2Last.r810L14 j) (Base0Rank2Last.r810R14 j) h13
end ShadowRank2AtlasR4P1
