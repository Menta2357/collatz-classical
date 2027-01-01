import ShadowRank2AtlasR4P2
import Base0Rank2Extension
import Base0Rank2Last
namespace ShadowRank2AtlasR5P1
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


theorem row298_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^181*(2*(298+768*j)+1) → Transfer i) :
    Transfer (298+768*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h|h|h
  · have eq : 298+768*j = 298+2304*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR3P1.row298_2304 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 298+768*j = 1066+2304*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR3P1.row1066_2304 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 298+768*j = 1834+2304*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR4P1.row1834_2304 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row1450_1536 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^184*(2*(1450+1536*j)+1) → Transfer i) :
    Transfer (1450+1536*j) := by
  have p0 : Transfer (90+96*j) := by
    rw [show 90+96*j = 90+96*(0+1*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (13066+13824*j) := by
    rw [show 13066+13824*j = 10+768*(17+18*j) by omega]
    apply ShadowRank2AtlasR4P1.row10_768 (17+18*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (11613+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (1632+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (2901+3072*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r1450L0 j) (Base0Rank2Extension.r1450R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r1450L1 j) (Base0Rank2Extension.r1450R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r1450L2 j) (Base0Rank2Extension.r1450R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r1450L3 j) (Base0Rank2Extension.r1450R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r1450L4 j) (Base0Rank2Extension.r1450R4 j) h3)
  exact transport (Base0Rank2Extension.r1450L5 j) (Base0Rank2Extension.r1450R5 j) h4
theorem row42_1536 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^186*(2*(42+1536*j)+1) → Transfer i) :
    Transfer (42+1536*j) := by
  have p0 : Transfer (1+48*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (82+2304*j) := by
    rw [show 82+2304*j = 82+288*(0+8*j) by omega]
    apply ShadowRank2AtlasR1P1.row82_288 (0+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (1314+36864*j) := by
    rw [show 1314+36864*j = 66+96*(13+384*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (13+384*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (24+768*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (6346+196608*j) := by
    rw [show 6346+196608*j = 202+768*(8+256*j) by omega]
    apply ShadowRank2AtlasR2P1.row202_768 (8+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (3168+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (96+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (2314+73728*j) := by
    rw [show 2314+73728*j = 10+768*(3+96*j) by omega]
    apply ShadowRank2AtlasR4P1.row10_768 (3+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (378+12288*j) := by
    rw [show 378+12288*j = 90+96*(3+128*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (3+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (109090+3538944*j) := by
    rw [show 109090+3538944*j = 34+192*(568+18432*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (568+18432*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (12082+393216*j) := by
    rw [show 12082+393216*j = 82+96*(125+4096*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (125+4096*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (12066+393216*j) := by
    rw [show 12066+393216*j = 66+96*(125+4096*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (125+4096*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (52+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (370+12288*j) := by
    rw [show 370+12288*j = 82+96*(3+128*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (3+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p14 : Transfer (88+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p15 : Transfer (132+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (21+768*j) := pay _ (by unfold Clean; omega) (by omega)
  have p17 : Transfer (96+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p18 : Transfer (192+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r42L0 j) (Base0Rank2Last.r42R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r42L1 j) (Base0Rank2Last.r42R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r42L2 j) (Base0Rank2Last.r42R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r42L3 j) (Base0Rank2Last.r42R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r42L4 j) (Base0Rank2Last.r42R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r42L5 j) (Base0Rank2Last.r42R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r42L6 j) (Base0Rank2Last.r42R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r42L7 j) (Base0Rank2Last.r42R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r42L8 j) (Base0Rank2Last.r42R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r42L9 j) (Base0Rank2Last.r42R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Last.r42L10 j) (Base0Rank2Last.r42R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Last.r42L11 j) (Base0Rank2Last.r42R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Last.r42L12 j) (Base0Rank2Last.r42R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Last.r42L13 j) (Base0Rank2Last.r42R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Last.r42L14 j) (Base0Rank2Last.r42R14 j) h13)
  have h15 := p15 (transport (Base0Rank2Last.r42L15 j) (Base0Rank2Last.r42R15 j) h14)
  have h16 := p16 (transport (Base0Rank2Last.r42L16 j) (Base0Rank2Last.r42R16 j) h15)
  have h17 := p17 (transport (Base0Rank2Last.r42L17 j) (Base0Rank2Last.r42R17 j) h16)
  have h18 := p18 (transport (Base0Rank2Last.r42L18 j) (Base0Rank2Last.r42R18 j) h17)
  exact transport (Base0Rank2Last.r42L19 j) (Base0Rank2Last.r42R19 j) h18
theorem row426_4608 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^183*(2*(426+4608*j)+1) → Transfer i) :
    Transfer (426+4608*j) := by
  have p0 : Transfer (906+9216*j) := by
    rw [show 906+9216*j = 138+384*(2+24*j) by omega]
    apply ShadowRank2AtlasR3P1.row138_384 (2+24*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (339+3456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (168+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (448+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (72+768*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (9306+98304*j) := by
    rw [show 9306+98304*j = 90+96*(96+1024*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (96+1024*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (3925+41472*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (13956+147456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (2314+24576*j) := by
    rw [show 2314+24576*j = 10+768*(3+32*j) by omega]
    apply ShadowRank2AtlasR4P1.row10_768 (3+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (4578+49152*j) := by
    rw [show 4578+49152*j = 66+96*(47+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (47+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (3432+36864*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (1138+12288*j) := by
    rw [show 1138+12288*j = 82+96*(11+128*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (11+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (9106+98304*j) := by
    rw [show 9106+98304*j = 82+96*(94+1024*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (94+1024*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r426L0 j) (Base0Rank2Last.r426R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r426L1 j) (Base0Rank2Last.r426R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r426L2 j) (Base0Rank2Last.r426R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r426L3 j) (Base0Rank2Last.r426R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r426L4 j) (Base0Rank2Last.r426R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r426L5 j) (Base0Rank2Last.r426R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r426L6 j) (Base0Rank2Last.r426R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r426L7 j) (Base0Rank2Last.r426R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r426L8 j) (Base0Rank2Last.r426R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r426L9 j) (Base0Rank2Last.r426R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Last.r426L10 j) (Base0Rank2Last.r426R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Last.r426L11 j) (Base0Rank2Last.r426R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Last.r426L12 j) (Base0Rank2Last.r426R12 j) h11)
  exact transport (Base0Rank2Last.r426L13 j) (Base0Rank2Last.r426R13 j) h12
theorem row3498_4608 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^187*(2*(3498+4608*j)+1) → Transfer i) :
    Transfer (3498+4608*j) := by
  have p0 : Transfer (7050+9216*j) := by
    rw [show 7050+9216*j = 138+384*(18+24*j) by omega]
    apply ShadowRank2AtlasR3P1.row138_384 (18+24*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2643+3456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1320+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (3520+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (2338+3072*j) := by
    rw [show 2338+3072*j = 34+192*(12+16*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (12+16*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (1314+1728*j) := by
    rw [show 1314+1728*j = 66+96*(13+18*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (13+18*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (291+384*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (1312+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (4665+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p9 : Transfer (298570+393216*j) := by
    rw [show 298570+393216*j = 586+768*(388+512*j) by omega]
    apply ShadowRank2AtlasR4P1.row586_768 (388+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r3498L0 j) (Base0Rank2Last.r3498R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r3498L1 j) (Base0Rank2Last.r3498R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r3498L2 j) (Base0Rank2Last.r3498R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r3498L3 j) (Base0Rank2Last.r3498R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r3498L4 j) (Base0Rank2Last.r3498R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r3498L5 j) (Base0Rank2Last.r3498R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r3498L6 j) (Base0Rank2Last.r3498R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r3498L7 j) (Base0Rank2Last.r3498R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r3498L8 j) (Base0Rank2Last.r3498R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r3498L9 j) (Base0Rank2Last.r3498R9 j) h8)
  exact transport (Base0Rank2Last.r3498L10 j) (Base0Rank2Last.r3498R10 j) h9
theorem row8874_24576 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^176*(2*(8874+24576*j)+1) → Transfer i) :
    Transfer (8874+24576*j) := by
  have p0 : Transfer (2218+6144*j) := by
    rw [show 2218+6144*j = 2218+6144*(0+1*j) by omega]
    apply ShadowRank2AtlasR4P1.row2218_6144 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (35499+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r8874L0 j) (Base0Rank2Last.r8874R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r8874L1 j) (Base0Rank2Last.r8874R1 j) h0)
  exact transport (Base0Rank2Last.r8874L2 j) (Base0Rank2Last.r8874R2 j) h1
theorem row15018_24576 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^163*(2*(15018+24576*j)+1) → Transfer i) :
    Transfer (15018+24576*j) := by
  have p0 : Transfer (3754+6144*j) := by
    rw [show 3754+6144*j = 3754+6144*(0+1*j) by omega]
    apply ShadowRank2AtlasR4P1.row3754_6144 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (60075+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r15018L0 j) (Base0Rank2Last.r15018R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r15018L1 j) (Base0Rank2Last.r15018R1 j) h0)
  exact transport (Base0Rank2Last.r15018L2 j) (Base0Rank2Last.r15018R2 j) h1
end ShadowRank2AtlasR5P1
