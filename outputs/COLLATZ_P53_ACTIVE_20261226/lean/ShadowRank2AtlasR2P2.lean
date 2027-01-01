import ShadowRank2AtlasR2P1
import Base0Rank2Extension
namespace ShadowRank2AtlasR2P2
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


theorem row90_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^172*(2*(90+1152*j)+1) → Transfer i) :
    Transfer (90+1152*j) := by
  have p0 : Transfer (738+9216*j) := by
    rw [show 738+9216*j = 66+96*(7+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (7+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (276+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (103+1296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (17698+221184*j) := by
    rw [show 17698+221184*j = 34+192*(92+1152*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (92+1152*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (1954+24576*j) := by
    rw [show 1954+24576*j = 34+192*(10+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (10+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (546+6912*j) := by
    rw [show 546+6912*j = 66+96*(5+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (5+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (544+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r90L0 j) (Base0Rank2Extension.r90R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r90L1 j) (Base0Rank2Extension.r90R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r90L2 j) (Base0Rank2Extension.r90R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r90L3 j) (Base0Rank2Extension.r90R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r90L4 j) (Base0Rank2Extension.r90R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r90L5 j) (Base0Rank2Extension.r90R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r90L6 j) (Base0Rank2Extension.r90R6 j) h5)
  exact transport (Base0Rank2Extension.r90L7 j) (Base0Rank2Extension.r90R7 j) h6
theorem row186_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^174*(2*(186+1152*j)+1) → Transfer i) :
    Transfer (186+1152*j) := by
  have p0 : Transfer (1506+9216*j) := by
    rw [show 1506+9216*j = 66+96*(15+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (15+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (16056+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (4011+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (18052+110592*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (1122+6912*j) := by
    rw [show 1122+6912*j = 66+96*(11+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (11+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (1992+12288*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (95650+589824*j) := by
    rw [show 95650+589824*j = 34+192*(498+3072*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (498+3072*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r186L0 j) (Base0Rank2Extension.r186R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r186L1 j) (Base0Rank2Extension.r186R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r186L2 j) (Base0Rank2Extension.r186R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r186L3 j) (Base0Rank2Extension.r186R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r186L4 j) (Base0Rank2Extension.r186R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r186L5 j) (Base0Rank2Extension.r186R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r186L6 j) (Base0Rank2Extension.r186R6 j) h5)
  exact transport (Base0Rank2Extension.r186L7 j) (Base0Rank2Extension.r186R7 j) h6
theorem row282_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^165*(2*(282+1152*j)+1) → Transfer i) :
    Transfer (282+1152*j) := by
  have p0 : Transfer (1506+6144*j) := by
    rw [show 1506+6144*j = 66+96*(15+64*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (15+64*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1128+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2256+9216*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (36108+147456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (11424+46656*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (18052+73728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (1696+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r282L0 j) (Base0Rank2Extension.r282R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r282L1 j) (Base0Rank2Extension.r282R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r282L2 j) (Base0Rank2Extension.r282R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r282L3 j) (Base0Rank2Extension.r282R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r282L4 j) (Base0Rank2Extension.r282R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r282L5 j) (Base0Rank2Extension.r282R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r282L6 j) (Base0Rank2Extension.r282R6 j) h5)
  exact transport (Base0Rank2Extension.r282L7 j) (Base0Rank2Extension.r282R7 j) h6
theorem row474_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^172*(2*(474+1152*j)+1) → Transfer i) :
    Transfer (474+1152*j) := by
  have p0 : Transfer (3810+9216*j) := by
    rw [show 3810+9216*j = 66+96*(39+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (39+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2539+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (91426+221184*j) := by
    rw [show 91426+221184*j = 34+192*(476+1152*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (476+1152*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (2536+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (2850+6912*j) := by
    rw [show 2850+6912*j = 66+96*(29+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (29+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (2848+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r474L0 j) (Base0Rank2Extension.r474R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r474L1 j) (Base0Rank2Extension.r474R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r474L2 j) (Base0Rank2Extension.r474R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r474L3 j) (Base0Rank2Extension.r474R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r474L4 j) (Base0Rank2Extension.r474R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r474L5 j) (Base0Rank2Extension.r474R5 j) h4)
  exact transport (Base0Rank2Extension.r474L6 j) (Base0Rank2Extension.r474R6 j) h5
theorem row570_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^168*(2*(570+1152*j)+1) → Transfer i) :
    Transfer (570+1152*j) := by
  have p0 : Transfer (4578+9216*j) := by
    rw [show 4578+9216*j = 66+96*(47+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (47+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (3432+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (97632+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (109836+221184*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (34752+69984*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (54916+110592*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (3426+6912*j) := by
    rw [show 3426+6912*j = 66+96*(35+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (35+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (24354+49152*j) := by
    rw [show 24354+49152*j = 66+96*(253+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (253+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (3424+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r570L0 j) (Base0Rank2Extension.r570R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r570L1 j) (Base0Rank2Extension.r570R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r570L2 j) (Base0Rank2Extension.r570R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r570L3 j) (Base0Rank2Extension.r570R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r570L4 j) (Base0Rank2Extension.r570R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r570L5 j) (Base0Rank2Extension.r570R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r570L6 j) (Base0Rank2Extension.r570R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r570L7 j) (Base0Rank2Extension.r570R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r570L8 j) (Base0Rank2Extension.r570R8 j) h7)
  exact transport (Base0Rank2Extension.r570L9 j) (Base0Rank2Extension.r570R9 j) h8
theorem row858_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^172*(2*(858+1152*j)+1) → Transfer i) :
    Transfer (858+1152*j) := by
  have p0 : Transfer (6882+9216*j) := by
    rw [show 6882+9216*j = 66+96*(71+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (71+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (4587+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (165154+221184*j) := by
    rw [show 165154+221184*j = 34+192*(860+1152*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (860+1152*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (4584+6144*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (5154+6912*j) := by
    rw [show 5154+6912*j = 66+96*(53+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (53+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (5152+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r858L0 j) (Base0Rank2Extension.r858R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r858L1 j) (Base0Rank2Extension.r858R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r858L2 j) (Base0Rank2Extension.r858R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r858L3 j) (Base0Rank2Extension.r858R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r858L4 j) (Base0Rank2Extension.r858R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r858L5 j) (Base0Rank2Extension.r858R5 j) h4)
  exact transport (Base0Rank2Extension.r858L6 j) (Base0Rank2Extension.r858R6 j) h5
theorem row954_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^170*(2*(954+1152*j)+1) → Transfer i) :
    Transfer (954+1152*j) := by
  have p0 : Transfer (7650+9216*j) := by
    rw [show 7650+9216*j = 66+96*(79+96*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (79+96*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (81592+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (20395+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (163165+196608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (5730+6912*j) := by
    rw [show 5730+6912*j = 66+96*(59+72*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (59+72*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (40738+49152*j) := by
    rw [show 40738+49152*j = 34+192*(212+256*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (212+256*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (5728+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r954L0 j) (Base0Rank2Extension.r954R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r954L1 j) (Base0Rank2Extension.r954R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r954L2 j) (Base0Rank2Extension.r954R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r954L3 j) (Base0Rank2Extension.r954R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r954L4 j) (Base0Rank2Extension.r954R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r954L5 j) (Base0Rank2Extension.r954R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r954L6 j) (Base0Rank2Extension.r954R6 j) h5)
  exact transport (Base0Rank2Extension.r954L7 j) (Base0Rank2Extension.r954R7 j) h6
end ShadowRank2AtlasR2P2
