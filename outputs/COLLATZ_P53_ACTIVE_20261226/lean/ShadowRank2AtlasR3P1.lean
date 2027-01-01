import ShadowRank2AtlasR2P3
import Base0Rank2Extension
namespace ShadowRank2AtlasR3P1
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


theorem row90_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^174*(2*(90+96*j)+1) → Transfer i) :
    Transfer (90+96*j) := by
  have split : j%12=0 ∨ j%12=1 ∨ j%12=2 ∨ j%12=3 ∨ j%12=4 ∨ j%12=5 ∨ j%12=6 ∨ j%12=7 ∨ j%12=8 ∨ j%12=9 ∨ j%12=10 ∨ j%12=11 := by omega
  rcases split with h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 90+96*j = 90+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row90_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 186+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row186_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 282+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row282_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 378+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P3.row378_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 474+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row474_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 570+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row570_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 666+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row666_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 762+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P3.row762_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 858+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row858_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 954+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P2.row954_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 1050+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR1P2.row1050_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 90+96*j = 1146+1152*(0+1*(j/12)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P3.row1146_1152 (0+1*(j/12))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row298_2304 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^170*(2*(298+2304*j)+1) → Transfer i) :
    Transfer (298+2304*j) := by
  have p0 : Transfer (202+1536*j) := by
    rw [show 202+1536*j = 202+768*(0+2*j) by omega]
    apply ShadowRank2AtlasR2P1.row202_768 (0+2*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (3243+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1618+12288*j) := by
    rw [show 1618+12288*j = 82+96*(16+128*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (16+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (25890+196608*j) := by
    rw [show 25890+196608*j = 66+96*(269+2048*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (269+2048*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (226+1728*j) := by
    rw [show 226+1728*j = 34+192*(1+9*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (1+9*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (600+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (900+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (199+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (448+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (1593+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r298L0 j) (Base0Rank2Extension.r298R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r298L1 j) (Base0Rank2Extension.r298R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r298L2 j) (Base0Rank2Extension.r298R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r298L3 j) (Base0Rank2Extension.r298R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r298L4 j) (Base0Rank2Extension.r298R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r298L5 j) (Base0Rank2Extension.r298R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r298L6 j) (Base0Rank2Extension.r298R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r298L7 j) (Base0Rank2Extension.r298R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r298L8 j) (Base0Rank2Extension.r298R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r298L9 j) (Base0Rank2Extension.r298R9 j) h8)
  exact transport (Base0Rank2Extension.r298L10 j) (Base0Rank2Extension.r298R10 j) h9
theorem row1066_2304 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^171*(2*(1066+2304*j)+1) → Transfer i) :
    Transfer (1066+2304*j) := by
  have p0 : Transfer (178+384*j) := by
    rw [show 178+384*j = 82+96*(1+4*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (1+4*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1608+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (5719+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (22872+49152*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (7236+15552*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (535+1152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (91426+196608*j) := by
    rw [show 91426+196608*j = 34+192*(476+1024*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (476+1024*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (802+1728*j) := by
    rw [show 802+1728*j = 34+192*(4+9*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (4+9*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (2136+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (3204+6912*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (711+1536*j) := pay _ (by unfold Clean; omega) (by omega)
  have p11 : Transfer (1600+3456*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (5689+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r1066L0 j) (Base0Rank2Extension.r1066R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r1066L1 j) (Base0Rank2Extension.r1066R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r1066L2 j) (Base0Rank2Extension.r1066R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r1066L3 j) (Base0Rank2Extension.r1066R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Extension.r1066L4 j) (Base0Rank2Extension.r1066R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Extension.r1066L5 j) (Base0Rank2Extension.r1066R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Extension.r1066L6 j) (Base0Rank2Extension.r1066R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Extension.r1066L7 j) (Base0Rank2Extension.r1066R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Extension.r1066L8 j) (Base0Rank2Extension.r1066R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Extension.r1066L9 j) (Base0Rank2Extension.r1066R9 j) h8)
  have h10 := p10 (transport (Base0Rank2Extension.r1066L10 j) (Base0Rank2Extension.r1066R10 j) h9)
  have h11 := p11 (transport (Base0Rank2Extension.r1066L11 j) (Base0Rank2Extension.r1066R11 j) h10)
  have h12 := p12 (transport (Base0Rank2Extension.r1066L12 j) (Base0Rank2Extension.r1066R12 j) h11)
  exact transport (Base0Rank2Extension.r1066L13 j) (Base0Rank2Extension.r1066R13 j) h12
theorem row138_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^176*(2*(138+384*j)+1) → Transfer i) :
    Transfer (138+384*j) := by
  have p0 : Transfer (34+96*j) := by
    rw [show 34+96*j = 34+96*(0+1*j) by omega]
    apply ShadowRank2AtlasR2P1.row34_96 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (277+768*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r138L0 j) (Base0Rank2Extension.r138R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r138L1 j) (Base0Rank2Extension.r138R1 j) h0)
  exact transport (Base0Rank2Extension.r138L2 j) (Base0Rank2Extension.r138R2 j) h1
theorem row234_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^163*(2*(234+384*j)+1) → Transfer i) :
    Transfer (234+384*j) := by
  have p0 : Transfer (58+96*j) := by
    rw [show 58+96*j = 58+96*(0+1*j) by omega]
    apply ShadowRank2AtlasR2P1.row58_96 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (469+768*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (7515+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r234L0 j) (Base0Rank2Extension.r234R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r234L1 j) (Base0Rank2Extension.r234R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r234L2 j) (Base0Rank2Extension.r234R2 j) h1)
  exact transport (Base0Rank2Extension.r234L3 j) (Base0Rank2Extension.r234R3 j) h2
theorem row330_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^162*(2*(330+384*j)+1) → Transfer i) :
    Transfer (330+384*j) := by
  have p0 : Transfer (82+96*j) := by
    rw [show 82+96*j = 82+96*(0+1*j) by omega]
    apply ShadowRank2AtlasR2P1.row82_96 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (744+864*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2647+3072*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (1984+2304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Extension.r330L0 j) (Base0Rank2Extension.r330R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Extension.r330L1 j) (Base0Rank2Extension.r330R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Extension.r330L2 j) (Base0Rank2Extension.r330R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Extension.r330L3 j) (Base0Rank2Extension.r330R3 j) h2)
  exact transport (Base0Rank2Extension.r330L4 j) (Base0Rank2Extension.r330R4 j) h3
end ShadowRank2AtlasR3P1
