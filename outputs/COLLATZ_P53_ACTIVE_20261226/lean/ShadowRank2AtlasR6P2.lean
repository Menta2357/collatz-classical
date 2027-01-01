import ShadowRank2AtlasR6P1
import Base0Rank2Phase18
namespace ShadowRank2AtlasR6P2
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


theorem row114_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^186*(2*(114+384*j)+1) → Transfer i) :
    Transfer (114+384*j) := by
  have p0 : Transfer (1834+6144*j) := by
    rw [show 1834+6144*j = 298+768*(2+8*j) by omega]
    apply ShadowRank2AtlasR5P1.row298_768 (2+8*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (12384+41472*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (176130+589824*j) := by
    rw [show 176130+589824*j = 66+96*(1834+6144*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (1834+6144*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (29346+98304*j) := by
    rw [show 29346+98304*j = 66+96*(305+1024*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (305+1024*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (58690+196608*j) := by
    rw [show 58690+196608*j = 34+96*(611+2048*j) by omega]
    apply ShadowRank2AtlasR2P1.row34_96 (611+2048*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (3667+12288*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (7330+24576*j) := by
    rw [show 7330+24576*j = 34+192*(38+128*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (38+128*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (14658+49152*j) := by
    rw [show 14658+49152*j = 66+96*(152+512*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (152+512*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (131928+442368*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (29316+98304*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Phase18.r114L0 j) (Base0Rank2Phase18.r114R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Phase18.r114L1 j) (Base0Rank2Phase18.r114R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Phase18.r114L2 j) (Base0Rank2Phase18.r114R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Phase18.r114L3 j) (Base0Rank2Phase18.r114R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Phase18.r114L4 j) (Base0Rank2Phase18.r114R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Phase18.r114L5 j) (Base0Rank2Phase18.r114R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Phase18.r114L6 j) (Base0Rank2Phase18.r114R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Phase18.r114L7 j) (Base0Rank2Phase18.r114R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Phase18.r114L8 j) (Base0Rank2Phase18.r114R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Phase18.r114L9 j) (Base0Rank2Phase18.r114R9 j) h8)
  exact transport (Base0Rank2Phase18.r114L10 j) (Base0Rank2Phase18.r114R10 j) h9
end ShadowRank2AtlasR6P2
