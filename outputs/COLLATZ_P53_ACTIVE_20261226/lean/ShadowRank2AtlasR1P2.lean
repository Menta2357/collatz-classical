import ShadowRank2AtlasR1P1
import Base0Rank2Extension
namespace ShadowRank2AtlasR1P2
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

theorem row394_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^156*(2*(394+768*j)+1) → Transfer i) :
    Transfer (394+768*j) := by
  have p0 : Transfer (24+48*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (12664+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (56991+110592*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (75987+147456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (7123+13824*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (3160+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (4740+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (789+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r394L0 j) (Base0Rank2Partial.r394R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r394L1 j) (Base0Rank2Partial.r394R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r394L2 j) (Base0Rank2Partial.r394R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r394L3 j) (Base0Rank2Partial.r394R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r394L4 j) (Base0Rank2Partial.r394R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r394L5 j) (Base0Rank2Partial.r394R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r394L6 j) (Base0Rank2Partial.r394R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r394L7 j) (Base0Rank2Partial.r394R7 j) h6)
  exact transport (Base0Rank2Partial.r394L8 j) (Base0Rank2Partial.r394R8 j) h7
theorem row178_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^156*(2*(178+1152*j)+1) → Transfer i) :
    Transfer (178+1152*j) := by
  have p0 : Transfer (33+216*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (3832+24576*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (5748+36864*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (1915+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (715+4608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (7632+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r178L0 j) (Base0Rank2Partial.r178R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r178L1 j) (Base0Rank2Partial.r178R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r178L2 j) (Base0Rank2Partial.r178R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r178L3 j) (Base0Rank2Partial.r178R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r178L4 j) (Base0Rank2Partial.r178R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r178L5 j) (Base0Rank2Partial.r178R5 j) h4)
  exact transport (Base0Rank2Partial.r178L6 j) (Base0Rank2Partial.r178R6 j) h5
theorem row466_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^162*(2*(466+1152*j)+1) → Transfer i) :
    Transfer (466+1152*j) := by
  have p0 : Transfer (2808+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (4212+10368*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (79833+196608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (1437004+3538944*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (159660+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (404139+995328*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (718468+1769472*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (933+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (8403+20736*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r466L0 j) (Base0Rank2Partial.r466R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r466L1 j) (Base0Rank2Partial.r466R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r466L2 j) (Base0Rank2Partial.r466R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r466L3 j) (Base0Rank2Partial.r466R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r466L4 j) (Base0Rank2Partial.r466R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r466L5 j) (Base0Rank2Partial.r466R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r466L6 j) (Base0Rank2Partial.r466R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r466L7 j) (Base0Rank2Partial.r466R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r466L8 j) (Base0Rank2Partial.r466R8 j) h7)
  exact transport (Base0Rank2Partial.r466L9 j) (Base0Rank2Partial.r466R9 j) h8
theorem row754_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^159*(2*(754+1152*j)+1) → Transfer i) :
    Transfer (754+1152*j) := by
  have p0 : Transfer (4024+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (18111+27648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (193191+294912*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (12072+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (13581+20736*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (257548+393216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (162976+248832*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (193156+294912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r754L0 j) (Base0Rank2Partial.r754R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r754L1 j) (Base0Rank2Partial.r754R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r754L2 j) (Base0Rank2Partial.r754R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r754L3 j) (Base0Rank2Partial.r754R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r754L4 j) (Base0Rank2Partial.r754R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r754L5 j) (Base0Rank2Partial.r754R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r754L6 j) (Base0Rank2Partial.r754R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r754L7 j) (Base0Rank2Partial.r754R7 j) h6)
  exact transport (Base0Rank2Partial.r754L8 j) (Base0Rank2Partial.r754R8 j) h7
theorem row1042_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^160*(2*(1042+1152*j)+1) → Transfer i) :
    Transfer (1042+1152*j) := by
  have p0 : Transfer (5560+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (25023+27648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (266919+294912*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (16680+18432*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (177927+196608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (9607897+10616832*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (266884+294912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (800856+884736*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (50052+55296*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Partial.r1042L0 j) (Base0Rank2Partial.r1042R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Partial.r1042L1 j) (Base0Rank2Partial.r1042R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Partial.r1042L2 j) (Base0Rank2Partial.r1042R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Partial.r1042L3 j) (Base0Rank2Partial.r1042R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Partial.r1042L4 j) (Base0Rank2Partial.r1042R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Partial.r1042L5 j) (Base0Rank2Partial.r1042R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Partial.r1042L6 j) (Base0Rank2Partial.r1042R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Partial.r1042L7 j) (Base0Rank2Partial.r1042R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Partial.r1042L8 j) (Base0Rank2Partial.r1042R8 j) h7)
  exact transport (Base0Rank2Partial.r1042L9 j) (Base0Rank2Partial.r1042R9 j) h8
theorem row666_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^153*(2*(666+1152*j)+1) → Transfer i) :
    Transfer (666+1152*j) := by
  have p0 : Transfer (27+48*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (4000+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r666L0 j) (Base0Rank2Extension.r666R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r666L1 j) (Base0Rank2Extension.r666R1 j) h0)
  exact transport (Base0Rank2Extension.r666L2 j) (Base0Rank2Extension.r666R2 j) h1
theorem row1050_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^153*(2*(1050+1152*j)+1) → Transfer i) :
    Transfer (1050+1152*j) := by
  have p0 : Transfer (43+48*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (6304+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r1050L0 j) (Base0Rank2Extension.r1050R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r1050L1 j) (Base0Rank2Extension.r1050R1 j) h0)
  exact transport (Base0Rank2Extension.r1050L2 j) (Base0Rank2Extension.r1050R2 j) h1
end ShadowRank2AtlasR1P2
