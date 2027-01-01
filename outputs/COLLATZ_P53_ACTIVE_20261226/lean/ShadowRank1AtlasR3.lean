import ShadowRank1AtlasR2
import Base0Rank1Complete
namespace ShadowRank1AtlasR3
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean BoundedClean)
open Base0Rank1Complete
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

theorem row964_1728 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^123*(2*(964+1728*j)+1) → Transfer i) :
    Transfer (964+1728*j) := by
  have p0 : Transfer (13720+24576*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (219531+393216*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (1875453+3359232*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (2963679+5308416*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (1667064+2985984*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (2634372+4718592*j) := by
    rw [show 2634372+4718592*j=36+288*(9147+16384*j) by omega]
    apply ShadowRank1AtlasR2.row36_288
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r964_1728L0 j) (r964_1728R0 j) hx)
  have h1 := p1 (transport (r964_1728L1 j) (r964_1728R1 j) h0)
  have h2 := p2 (transport (r964_1728L2 j) (r964_1728R2 j) h1)
  have h3 := p3 (transport (r964_1728L3 j) (r964_1728R3 j) h2)
  have h4 := p4 (transport (r964_1728L4 j) (r964_1728R4 j) h3)
  have h5 := p5 (transport (r964_1728L5 j) (r964_1728R5 j) h4)
  exact transport (r964_1728L6 j) (r964_1728R6 j) h5

theorem row448_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^149*(2*(448+1152*j)+1) → Transfer i) :
    Transfer (448+1152*j) := by
  have p0 : Transfer (2392+6144*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (172299+442368*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (86148+221184*j) := by
    rw [show 86148+221184*j=36+288*(299+768*j) by omega]
    apply ShadowRank1AtlasR2.row36_288
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (516952+1327104*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (4135596+10616832*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (6978819+17915904*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (184011+472392*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (334983172+859963392*j) := by
    rw [show 334983172+859963392*j=4+288*(1163136+2985984*j) by omega]
    apply ShadowRank1AtlasR2.row4_288
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (117634692+301989888*j) := by
    rw [show 117634692+301989888*j=228+288*(408453+1048576*j) by omega]
    apply ShadowRank1AtlasR1.row228_288
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r448_1152L0 j) (r448_1152R0 j) hx)
  have h1 := p1 (transport (r448_1152L1 j) (r448_1152R1 j) h0)
  have h2 := p2 (transport (r448_1152L2 j) (r448_1152R2 j) h1)
  have h3 := p3 (transport (r448_1152L3 j) (r448_1152R3 j) h2)
  have h4 := p4 (transport (r448_1152L4 j) (r448_1152R4 j) h3)
  have h5 := p5 (transport (r448_1152L5 j) (r448_1152R5 j) h4)
  have h6 := p6 (transport (r448_1152L6 j) (r448_1152R6 j) h5)
  have h7 := p7 (transport (r448_1152L7 j) (r448_1152R7 j) h6)
  have h8 := p8 (transport (r448_1152L8 j) (r448_1152R8 j) h7)
  exact transport (r448_1152L9 j) (r448_1152R9 j) h8

theorem row832_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^115*(2*(832+1152*j)+1) → Transfer i) :
    Transfer (832+1152*j) := by
  have p0 : Transfer (4440+6144*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (6660+9216*j) := by
    rw [show 6660+9216*j=36+288*(23+32*j) by omega]
    apply ShadowRank1AtlasR2.row36_288
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r832_1152L0 j) (r832_1152R0 j) hx)
  have h1 := p1 (transport (r832_1152L1 j) (r832_1152R1 j) h0)
  exact transport (r832_1152L2 j) (r832_1152R2 j) h1

end ShadowRank1AtlasR3
