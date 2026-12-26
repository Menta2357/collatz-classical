import ShadowRank2AtlasR5P1
import Base0Rank2Last
namespace ShadowRank2AtlasR5P2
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


theorem row21162_24576 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^171*(2*(21162+24576*j)+1) → Transfer i) :
    Transfer (21162+24576*j) := by
  have p0 : Transfer (5290+6144*j) := by
    rw [show 5290+6144*j = 5290+6144*(0+1*j) by omega]
    apply ShadowRank2AtlasR4P1.row5290_6144 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1523746+1769472*j) := by
    rw [show 1523746+1769472*j = 34+192*(7936+9216*j) by omega]
    apply ShadowRank2AtlasR1P1.row34_192 (7936+9216*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r21162L0 j) (Base0Rank2Last.r21162R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r21162L1 j) (Base0Rank2Last.r21162R1 j) h0)
  exact transport (Base0Rank2Last.r21162L2 j) (Base0Rank2Last.r21162R2 j) h1
end ShadowRank2AtlasR5P2
