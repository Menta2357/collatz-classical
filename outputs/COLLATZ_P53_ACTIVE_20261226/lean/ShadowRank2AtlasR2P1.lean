import ShadowRank2AtlasR1P2
import Base0Rank2Extension
namespace ShadowRank2AtlasR2P1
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


theorem row58_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^163*(2*(58+96*j)+1) → Transfer i) :
    Transfer (58+96*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h|h|h
  · have eq : 58+96*j = 58+288*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row58_288 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 58+96*j = 154+288*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row154_288 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 58+96*j = 250+288*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row250_288 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row178_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^162*(2*(178+288*j)+1) → Transfer i) :
    Transfer (178+288*j) := by
  have split : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases split with h|h|h|h
  · have eq : 178+288*j = 178+1152*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row178_1152 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 178+288*j = 466+1152*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row466_1152 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 178+288*j = 754+1152*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row754_1152 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 178+288*j = 1042+1152*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row1042_1152 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row82_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^162*(2*(82+96*j)+1) → Transfer i) :
    Transfer (82+96*j) := by
  have split : j%12=0 ∨ j%12=1 ∨ j%12=2 ∨ j%12=3 ∨ j%12=4 ∨ j%12=5 ∨ j%12=6 ∨ j%12=7 ∨ j%12=8 ∨ j%12=9 ∨ j%12=10 ∨ j%12=11 := by omega
  rcases split with h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 82+96*j = 82+288*(0+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row82_288 (0+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 178+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row178_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 274+288*(0+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row274_288 (0+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 82+288*(1+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row82_288 (1+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 466+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row466_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 274+288*(1+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row274_288 (1+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 82+288*(2+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row82_288 (2+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 754+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row754_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 274+288*(2+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row274_288 (2+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 82+288*(3+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row82_288 (3+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 1042+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row1042_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 82+96*j = 274+288*(3+4*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P1.row274_288 (3+4*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row34_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^176*(2*(34+96*j)+1) → Transfer i) :
    Transfer (34+96*j) := by
  have p0 : Transfer (568+1536*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (27298+73728*j) := by
    rw [show 27298+73728*j = 34+192*(142+384*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (142+384*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (436770+1179648*j) := by
    rw [show 436770+1179648*j = 66+96*(4549+12288*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (4549+12288*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (9090+24576*j) := by
    rw [show 9090+24576*j = 66+96*(94+256*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (94+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (4537+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (13602+36864*j) := by
    rw [show 13602+36864*j = 66+96*(141+384*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (141+384*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (105+288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (951+2592*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (144376+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (216564+589824*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (6754+18432*j) := by
    rw [show 6754+18432*j = 34+192*(35+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (35+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (13506+36864*j) := by
    rw [show 13506+36864*j = 66+96*(140+384*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (140+384*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (2848+7776*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (18001+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (162015+442368*j) := pay _ (by unfold Clean; omega) (by omega)
  have p15 : Transfer (91128+248832*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (144004+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p17 : Transfer (418+1152*j) := by
    rw [show 418+1152*j = 34+192*(2+6*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (2+6*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p18 : Transfer (4450+12288*j) := by
    rw [show 4450+12288*j = 34+192*(23+64*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (23+64*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p19 : Transfer (1668+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r34L0 j) (Base0Rank2Extension.r34R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r34L1 j) (Base0Rank2Extension.r34R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r34L2 j) (Base0Rank2Extension.r34R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r34L3 j) (Base0Rank2Extension.r34R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r34L4 j) (Base0Rank2Extension.r34R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r34L5 j) (Base0Rank2Extension.r34R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r34L6 j) (Base0Rank2Extension.r34R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r34L7 j) (Base0Rank2Extension.r34R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r34L8 j) (Base0Rank2Extension.r34R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r34L9 j) (Base0Rank2Extension.r34R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r34L10 j) (Base0Rank2Extension.r34R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r34L11 j) (Base0Rank2Extension.r34R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r34L12 j) (Base0Rank2Extension.r34R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r34L13 j) (Base0Rank2Extension.r34R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r34L14 j) (Base0Rank2Extension.r34R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r34L15 j) (Base0Rank2Extension.r34R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Extension.r34L16 j) (Base0Rank2Extension.r34R16 j) h15)
  have h17 := p17 (transport (Base0Rank2Extension.r34L17 j) (Base0Rank2Extension.r34R17 j) h16)
  have h18 := p18 (transport (Base0Rank2Extension.r34L18 j) (Base0Rank2Extension.r34R18 j) h17)
  have h19 := p19 (transport (Base0Rank2Extension.r34L19 j) (Base0Rank2Extension.r34R19 j) h18)
  exact transport (Base0Rank2Extension.r34L20 j) (Base0Rank2Extension.r34R20 j) h19
theorem row106_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^170*(2*(106+768*j)+1) → Transfer i) :
    Transfer (106+768*j) := by
  have p0 : Transfer (226+1536*j) := by
    rw [show 226+1536*j = 34+192*(1+8*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (1+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (450+3072*j) := by
    rw [show 450+3072*j = 66+96*(4+32*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (4+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (13+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (1314+9216*j) := by
    rw [show 1314+9216*j = 66+96*(13+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (13+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (738+5184*j) := by
    rw [show 738+5184*j = 66+96*(7+54*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (7+54*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (3490+24576*j) := by
    rw [show 3490+24576*j = 34+192*(18+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (18+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (3489+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (6624+46656*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (13956+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (162+1152*j) := by
    rw [show 162+1152*j = 66+96*(1+12*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (1+12*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (1720+12288*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (2580+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (859+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p13 : Transfer (7737+55296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (11605+82944*j) := pay _ (by unfold Clean; omega) (by omega)
  have p15 : Transfer (27508+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (856+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p17 : Transfer (480+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r106L0 j) (Base0Rank2Extension.r106R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r106L1 j) (Base0Rank2Extension.r106R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r106L2 j) (Base0Rank2Extension.r106R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r106L3 j) (Base0Rank2Extension.r106R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r106L4 j) (Base0Rank2Extension.r106R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r106L5 j) (Base0Rank2Extension.r106R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r106L6 j) (Base0Rank2Extension.r106R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r106L7 j) (Base0Rank2Extension.r106R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r106L8 j) (Base0Rank2Extension.r106R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r106L9 j) (Base0Rank2Extension.r106R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r106L10 j) (Base0Rank2Extension.r106R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r106L11 j) (Base0Rank2Extension.r106R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r106L12 j) (Base0Rank2Extension.r106R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r106L13 j) (Base0Rank2Extension.r106R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r106L14 j) (Base0Rank2Extension.r106R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r106L15 j) (Base0Rank2Extension.r106R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Extension.r106L16 j) (Base0Rank2Extension.r106R16 j) h15)
  have h17 := p17 (transport (Base0Rank2Extension.r106L17 j) (Base0Rank2Extension.r106R17 j) h16)
  exact transport (Base0Rank2Extension.r106L18 j) (Base0Rank2Extension.r106R18 j) h17
theorem row202_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^170*(2*(202+768*j)+1) → Transfer i) :
    Transfer (202+768*j) := by
  have p0 : Transfer (25+96*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (616+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (26296+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (39444+147456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (6573+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (315537+1179648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (199675+746496*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (105160+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (6562+24576*j) := by
    rw [show 6562+24576*j = 34+192*(34+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (34+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (13122+49152*j) := by
    rw [show 13122+49152*j = 66+96*(136+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (136+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (12456+46656*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (26244+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (610+2304*j) := by
    rw [show 610+2304*j = 34+192*(3+12*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (3+12*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (1624+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p14 : Transfer (2436+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (6496+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (1623+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r202L0 j) (Base0Rank2Extension.r202R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r202L1 j) (Base0Rank2Extension.r202R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r202L2 j) (Base0Rank2Extension.r202R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r202L3 j) (Base0Rank2Extension.r202R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r202L4 j) (Base0Rank2Extension.r202R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r202L5 j) (Base0Rank2Extension.r202R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r202L6 j) (Base0Rank2Extension.r202R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r202L7 j) (Base0Rank2Extension.r202R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r202L8 j) (Base0Rank2Extension.r202R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r202L9 j) (Base0Rank2Extension.r202R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r202L10 j) (Base0Rank2Extension.r202R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r202L11 j) (Base0Rank2Extension.r202R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r202L12 j) (Base0Rank2Extension.r202R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r202L13 j) (Base0Rank2Extension.r202R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r202L14 j) (Base0Rank2Extension.r202R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r202L15 j) (Base0Rank2Extension.r202R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Extension.r202L16 j) (Base0Rank2Extension.r202R16 j) h15)
  exact transport (Base0Rank2Extension.r202L17 j) (Base0Rank2Extension.r202R17 j) h16
theorem row490_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^174*(2*(490+768*j)+1) → Transfer i) :
    Transfer (490+768*j) := by
  have p0 : Transfer (994+1536*j) := by
    rw [show 994+1536*j = 34+192*(5+8*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (5+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (372+576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (744+1152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (1984+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (7906+12288*j) := by
    rw [show 7906+12288*j = 34+192*(41+64*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (41+64*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (15810+24576*j) := by
    rw [show 15810+24576*j = 66+96*(164+256*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (164+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (5922+9216*j) := by
    rw [show 5922+9216*j = 66+96*(61+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (61+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (31576+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (15778+24576*j) := by
    rw [show 15778+24576*j = 34+192*(82+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (82+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (11833+18432*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (17749+27648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p11 : Transfer (63108+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (738+1152*j) := by
    rw [show 738+1152*j = 66+96*(7+12*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (7+12*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (3936+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p14 : Transfer (11808+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (35424+55296*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (14944+23328*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p17 : Transfer (1700322+2654208*j) := by
    rw [show 1700322+2654208*j = 66+96*(17711+27648*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (17711+27648*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p18 : Transfer (125947+196608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p19 : Transfer (736+1152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p20 : Transfer (31416+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p21 : Transfer (2544772+3981312*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r490L0 j) (Base0Rank2Extension.r490R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r490L1 j) (Base0Rank2Extension.r490R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r490L2 j) (Base0Rank2Extension.r490R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r490L3 j) (Base0Rank2Extension.r490R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r490L4 j) (Base0Rank2Extension.r490R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r490L5 j) (Base0Rank2Extension.r490R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r490L6 j) (Base0Rank2Extension.r490R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r490L7 j) (Base0Rank2Extension.r490R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r490L8 j) (Base0Rank2Extension.r490R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r490L9 j) (Base0Rank2Extension.r490R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r490L10 j) (Base0Rank2Extension.r490R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r490L11 j) (Base0Rank2Extension.r490R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r490L12 j) (Base0Rank2Extension.r490R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Extension.r490L13 j) (Base0Rank2Extension.r490R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Extension.r490L14 j) (Base0Rank2Extension.r490R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Extension.r490L15 j) (Base0Rank2Extension.r490R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Extension.r490L16 j) (Base0Rank2Extension.r490R16 j) h15)
  have h17 := p17 (transport (Base0Rank2Extension.r490L17 j) (Base0Rank2Extension.r490R17 j) h16)
  have h18 := p18 (transport (Base0Rank2Extension.r490L18 j) (Base0Rank2Extension.r490R18 j) h17)
  have h19 := p19 (transport (Base0Rank2Extension.r490L19 j) (Base0Rank2Extension.r490R19 j) h18)
  have h20 := p20 (transport (Base0Rank2Extension.r490L20 j) (Base0Rank2Extension.r490R20 j) h19)
  have h21 := p21 (transport (Base0Rank2Extension.r490L21 j) (Base0Rank2Extension.r490R21 j) h20)
  exact transport (Base0Rank2Extension.r490L22 j) (Base0Rank2Extension.r490R22 j) h21
end ShadowRank2AtlasR2P1
