import ShadowRank1AtlasComplete
import Base0Rank2Last
namespace ShadowRank2AtlasReturns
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


theorem ret42 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^154*(2*(2730+24576*j)+1) → Transfer i) :
    Converges (Y (42+384*j)) → Converges (Y (2730+24576*j)) := by
  have p0 : Transfer (288+2592*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (5464+49152*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (1728+15552*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (10923+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hy
  have h0 := p0 (transport (Base0Rank2Last.ret42L0 j) (Base0Rank2Last.ret42R0 j) hy)
  have h1 := p1 (transport (Base0Rank2Last.ret42L1 j) (Base0Rank2Last.ret42R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.ret42L2 j) (Base0Rank2Last.ret42R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.ret42L3 j) (Base0Rank2Last.ret42R3 j) h2)
  exact transport (Base0Rank2Last.ret42L4 j) (Base0Rank2Last.ret42R4 j) h3
theorem ret298 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^154*(2*(19114+24576*j)+1) → Transfer i) :
    Converges (Y (298+384*j)) → Converges (Y (19114+24576*j)) := by
  have p0 : Transfer (2016+2592*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (19116+24576*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (12096+15552*j) := by
    apply ShadowRank1AtlasComplete.rank1 _ (by omega) (by omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (76459+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hy
  have h0 := p0 (transport (Base0Rank2Last.ret298L0 j) (Base0Rank2Last.ret298R0 j) hy)
  have h1 := p1 (transport (Base0Rank2Last.ret298L1 j) (Base0Rank2Last.ret298R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.ret298L2 j) (Base0Rank2Last.ret298R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.ret298L3 j) (Base0Rank2Last.ret298R3 j) h2)
  exact transport (Base0Rank2Last.ret298L4 j) (Base0Rank2Last.ret298R4 j) h3
end ShadowRank2AtlasReturns
