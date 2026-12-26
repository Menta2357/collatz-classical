import ShadowRank2AtlasR4P1
import Base0Rank2Last
namespace ShadowRank2AtlasR4P2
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


theorem row1962_4608 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^179*(2*(1962+4608*j)+1) → Transfer i) :
    Transfer (1962+4608*j) := by
  have p0 : Transfer (3978+9216*j) := by
    rw [show 3978+9216*j = 138+384*(10+24*j) by omega]
    apply ShadowRank2AtlasR3P1.row138_384 (10+24*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (1491+3456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (744+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (1984+4608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (1314+3072*j) := by
    rw [show 1314+3072*j = 66+96*(13+32*j) by omega]
    apply ShadowRank2AtlasR1P1.row66_96 (13+32*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (10506+24576*j) := by
    rw [show 10506+24576*j = 138+384*(27+64*j) by omega]
    apply ShadowRank2AtlasR3P1.row138_384 (27+64*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (163+384*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (736+1728*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (2617+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p9 : Transfer (3925+9216*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r1962L0 j) (Base0Rank2Last.r1962R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r1962L1 j) (Base0Rank2Last.r1962R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r1962L2 j) (Base0Rank2Last.r1962R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r1962L3 j) (Base0Rank2Last.r1962R3 j) h2)
  have h4 := p4 (transport (Base0Rank2Last.r1962L4 j) (Base0Rank2Last.r1962R4 j) h3)
  have h5 := p5 (transport (Base0Rank2Last.r1962L5 j) (Base0Rank2Last.r1962R5 j) h4)
  have h6 := p6 (transport (Base0Rank2Last.r1962L6 j) (Base0Rank2Last.r1962R6 j) h5)
  have h7 := p7 (transport (Base0Rank2Last.r1962L7 j) (Base0Rank2Last.r1962R7 j) h6)
  have h8 := p8 (transport (Base0Rank2Last.r1962L8 j) (Base0Rank2Last.r1962R8 j) h7)
  have h9 := p9 (transport (Base0Rank2Last.r1962L9 j) (Base0Rank2Last.r1962R9 j) h8)
  exact transport (Base0Rank2Last.r1962L10 j) (Base0Rank2Last.r1962R10 j) h9
end ShadowRank2AtlasR4P2
