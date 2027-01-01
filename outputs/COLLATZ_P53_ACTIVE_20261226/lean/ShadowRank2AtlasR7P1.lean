import ShadowRank2AtlasR6P2
import Base0Rank2Last
namespace ShadowRank2AtlasR7P1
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


theorem row810_1536 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^195*(2*(810+1536*j)+1) → Transfer i) :
    Transfer (810+1536*j) := by
  have split : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases split with h|h|h
  · have eq : 810+1536*j = 810+4608*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR4P1.row810_4608 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 810+1536*j = 2346+4608*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR6P1.row2346_4608 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 810+1536*j = 3882+4608*(0+1*(j/3)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR6P1.row3882_4608 (0+1*(j/3))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row18_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^186*(2*(18+96*j)+1) → Transfer i) :
    Transfer (18+96*j) := by
  have split : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases split with h|h|h|h
  · have eq : 18+96*j = 18+384*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR6P1.row18_384 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 18+96*j = 114+384*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR6P2.row114_384 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 18+96*j = 210+384*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P3.row210_384 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
  · have eq : 18+96*j = 306+384*(0+1*(j/4)) := by omega
    rw [eq] at pay ⊢
    apply ShadowRank2AtlasR2P3.row306_384 (0+1*(j/4))
    intro i cl size
    exact pay i cl (Nat.le_trans size (by omega))
theorem row6826_24576 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^187*(2*(6826+24576*j)+1) → Transfer i) :
    Transfer (6826+24576*j) := by
  have p0 : Transfer (426+1536*j) := by
    rw [show 426+1536*j = 426+1536*(0+1*j) by omega]
    apply ShadowRank2AtlasR6P1.row426_1536 (0+1*j)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2880+10368*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (54616+196608*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (12960+46656*j) := by
    apply ShadowRank1AtlasComplete.bounded _ (by exact Or.inr ⟨by omega,by omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank2Last.r6826L0 j) (Base0Rank2Last.r6826R0 j) hx)
  have h1 := p1 (transport (Base0Rank2Last.r6826L1 j) (Base0Rank2Last.r6826R1 j) h0)
  have h2 := p2 (transport (Base0Rank2Last.r6826L2 j) (Base0Rank2Last.r6826R2 j) h1)
  have h3 := p3 (transport (Base0Rank2Last.r6826L3 j) (Base0Rank2Last.r6826R3 j) h2)
  exact transport (Base0Rank2Last.r6826L4 j) (Base0Rank2Last.r6826R4 j) h3
end ShadowRank2AtlasR7P1
