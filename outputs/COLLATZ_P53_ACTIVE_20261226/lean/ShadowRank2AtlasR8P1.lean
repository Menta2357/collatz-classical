import ShadowRank2AtlasR7P1
import Base0Rank2Last
namespace ShadowRank2AtlasR8P1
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


theorem row12970_24576 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^195*(2*(12970+24576*j)+1) → Transfer i) :
    Transfer (12970+24576*j) := by
  have p0 : Transfer (810+1536*j) := by
    rw [show 810+1536*j = 810+1536*(0+1*j) by omega]
    apply ShadowRank2AtlasR7P1.row810_1536 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (5472+10368*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (77826+147456*j) := by
    rw [show 77826+147456*j = 66+96*(810+1536*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (810+1536*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r12970L0 j) (Base0Rank2Last.r12970R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r12970L1 j) (Base0Rank2Last.r12970R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r12970L2 j) (Base0Rank2Last.r12970R2 j) h1)
  exact transport (Base0Rank2Last.r12970L3 j) (Base0Rank2Last.r12970R3 j) h2
end ShadowRank2AtlasR8P1
