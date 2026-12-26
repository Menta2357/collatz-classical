import ShadowRank2AtlasR5P2
import Base0Rank2Last
import Base0Rank2Phase18
namespace ShadowRank2AtlasR6P1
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


theorem row426_1536 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^187*(2*(426+1536*j)+1) → Transfer i) :
    Transfer (426+1536*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h|h|h
  · have eq : 426+1536*j = 426+4608*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR5P1.row426_4608 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 426+1536*j = 1962+4608*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR4P2.row1962_4608 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 426+1536*j = 3498+4608*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR5P1.row3498_4608 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row2346_4608 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^195*(2*(2346+4608*j)+1) → Transfer i) :
    Transfer (2346+4608*j) := by
  have p0 : Transfer (1570+3072*j) := by
    rw [show 1570+3072*j = 34+192*(8+16*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (8+16*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (75306+147456*j) := by
    rw [show 75306+147456*j = 42+1536*(49+96*j) by omega]
    apply ShadowRank2AtlasR5P1.row42_1536 (49+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (9412+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (4704+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (602154+1179648*j) := by
    rw [show 602154+1179648*j = 42+1536*(392+768*j) by omega]
    apply ShadowRank2AtlasR5P1.row42_1536 (392+768*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (15876+31104*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (18810+36864*j) := by
    rw [show 18810+36864*j = 378+1152*(16+32*j) by omega]
    apply ShadowRank2AtlasR2P3.row378_1152 (16+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (200647+393216*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (150474+294912*j) := by
    rw [show 150474+294912*j = 330+384*(391+768*j) by omega]
    apply ShadowRank2AtlasR3P1.row330_384 (391+768*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (18802+36864*j) := by
    rw [show 18802+36864*j = 82+288*(65+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row82_288 (65+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (25050+49152*j) := by
    rw [show 25050+49152*j = 90+96*(260+512*j) by omega]
    apply ShadowRank2AtlasR3P1.row90_96 (260+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (7044+13824*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (12520+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (3520+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p14 : Transfer (9387+18432*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r2346L0 j) (Base0Rank2Last.r2346R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r2346L1 j) (Base0Rank2Last.r2346R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r2346L2 j) (Base0Rank2Last.r2346R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r2346L3 j) (Base0Rank2Last.r2346R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r2346L4 j) (Base0Rank2Last.r2346R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r2346L5 j) (Base0Rank2Last.r2346R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r2346L6 j) (Base0Rank2Last.r2346R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r2346L7 j) (Base0Rank2Last.r2346R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r2346L8 j) (Base0Rank2Last.r2346R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r2346L9 j) (Base0Rank2Last.r2346R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Last.r2346L10 j) (Base0Rank2Last.r2346R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Last.r2346L11 j) (Base0Rank2Last.r2346R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Last.r2346L12 j) (Base0Rank2Last.r2346R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Last.r2346L13 j) (Base0Rank2Last.r2346R13 j) h12)
  have h14 := p14 (transport (Base0Rank2Last.r2346L14 j) (Base0Rank2Last.r2346R14 j) h13)
  exact transport (Base0Rank2Last.r2346L15 j) (Base0Rank2Last.r2346R15 j) h14
theorem row3882_4608 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^195*(2*(3882+4608*j)+1) → Transfer i) :
    Transfer (3882+4608*j) := by
  have p0 : Transfer (41514+49152*j) := by
    rw [show 41514+49152*j = 42+1536*(27+32*j) by omega]
    apply ShadowRank2AtlasR5P1.row42_1536 (27+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (5188+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2592+3072*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (7776+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (995370+1179648*j) := by
    rw [show 995370+1179648*j = 42+1536*(648+768*j) by omega]
    apply ShadowRank2AtlasR5P1.row42_1536 (648+768*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (26244+31104*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (31098+36864*j) := by
    rw [show 31098+36864*j = 1146+1152*(26+32*j) by omega]
    apply ShadowRank2AtlasR2P3.row1146_1152 (26+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (331719+393216*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (248778+294912*j) := by
    rw [show 248778+294912*j = 330+384*(647+768*j) by omega]
    apply ShadowRank2AtlasR3P1.row330_384 (647+768*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (31090+36864*j) := by
    rw [show 31090+36864*j = 274+288*(107+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row274_288 (107+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (41434+49152*j) := by
    rw [show 41434+49152*j = 58+96*(431+512*j) by omega]
    apply ShadowRank2AtlasR2P1.row58_96 (431+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (11652+13824*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (10354+12288*j) := by
    rw [show 10354+12288*j = 82+96*(107+128*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (107+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (15531+18432*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r3882L0 j) (Base0Rank2Last.r3882R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r3882L1 j) (Base0Rank2Last.r3882R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r3882L2 j) (Base0Rank2Last.r3882R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r3882L3 j) (Base0Rank2Last.r3882R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r3882L4 j) (Base0Rank2Last.r3882R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r3882L5 j) (Base0Rank2Last.r3882R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r3882L6 j) (Base0Rank2Last.r3882R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r3882L7 j) (Base0Rank2Last.r3882R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r3882L8 j) (Base0Rank2Last.r3882R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r3882L9 j) (Base0Rank2Last.r3882R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Last.r3882L10 j) (Base0Rank2Last.r3882R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Last.r3882L11 j) (Base0Rank2Last.r3882R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Last.r3882L12 j) (Base0Rank2Last.r3882R12 j) h11)
  have h13 := p13 (transport (Base0Rank2Last.r3882L13 j) (Base0Rank2Last.r3882R13 j) h12)
  exact transport (Base0Rank2Last.r3882L14 j) (Base0Rank2Last.r3882R14 j) h13
theorem row682_24576 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^186*(2*(682+24576*j)+1) → Transfer i) :
    Transfer (682+24576*j) := by
  have p0 : Transfer (42+1536*j) := by
    rw [show 42+1536*j = 42+1536*(0+1*j) by omega]
    apply ShadowRank2AtlasR5P1.row42_1536 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (5472+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2731+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r682L0 j) (Base0Rank2Last.r682R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r682L1 j) (Base0Rank2Last.r682R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r682L2 j) (Base0Rank2Last.r682R2 j) h1)
  exact transport (Base0Rank2Last.r682L3 j) (Base0Rank2Last.r682R3 j) h2
theorem row1194_3072 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^181*(2*(1194+3072*j)+1) → Transfer i) :
    Transfer (1194+3072*j) := by
  have p0 : Transfer (298+768*j) := by
    rw [show 298+768*j = 298+768*(0+1*j) by omega]
    apply ShadowRank2AtlasR5P1.row298_768 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2389+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r1194L0 j) (Base0Rank2Last.r1194R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r1194L1 j) (Base0Rank2Last.r1194R1 j) h0)
  exact transport (Base0Rank2Last.r1194L2 j) (Base0Rank2Last.r1194R2 j) h1
theorem row5802_6144 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^184*(2*(5802+6144*j)+1) → Transfer i) :
    Transfer (5802+6144*j) := by
  have p0 : Transfer (1450+1536*j) := by
    rw [show 1450+1536*j = 1450+1536*(0+1*j) by omega]
    apply ShadowRank2AtlasR5P1.row1450_1536 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (23211+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r5802L0 j) (Base0Rank2Last.r5802R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r5802L1 j) (Base0Rank2Last.r5802R1 j) h0)
  exact transport (Base0Rank2Last.r5802L2 j) (Base0Rank2Last.r5802R2 j) h1
theorem row18_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^186*(2*(18+384*j)+1) → Transfer i) :
    Transfer (18+384*j) := by
  have p0 : Transfer (298+6144*j) := by
    rw [show 298+6144*j = 298+768*(0+8*j) by omega]
    apply ShadowRank2AtlasR5P1.row298_768 (0+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2389+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1186+24576*j) := by
    rw [show 1186+24576*j = 34+192*(6+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (6+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (2370+49152*j) := by
    rw [show 2370+49152*j = 66+96*(24+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (24+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (4000+82944*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (4740+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (3042+62208*j) := by
    rw [show 3042+62208*j = 66+96*(31+648*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (31+648*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (900+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Phase18.r18L0 j) (Base0Rank2Phase18.r18R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Phase18.r18L1 j) (Base0Rank2Phase18.r18R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Phase18.r18L2 j) (Base0Rank2Phase18.r18R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Phase18.r18L3 j) (Base0Rank2Phase18.r18R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Phase18.r18L4 j) (Base0Rank2Phase18.r18R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Phase18.r18L5 j) (Base0Rank2Phase18.r18R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Phase18.r18L6 j) (Base0Rank2Phase18.r18R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Phase18.r18L7 j) (Base0Rank2Phase18.r18R7 j) h6)
  exact transport (Base0Rank2Phase18.r18L8 j) (Base0Rank2Phase18.r18R8 j) h7
end ShadowRank2AtlasR6P1
