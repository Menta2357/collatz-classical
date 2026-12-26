import ShadowRank1AtlasR1
import Base0Rank1Complete
namespace ShadowRank1AtlasR2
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

theorem row4_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^129*(2*(4+288*j)+1) → Transfer i) :
    Transfer (4+288*j) := by
  have p0 : Transfer (12+768*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (3256+196608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (4884+294912*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (9768+589824*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (912+55296*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (151+9216*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (6472+393216*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (10368+629856*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (20736+1259712*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (174763+10616832*j) := pay _ (by unfold Clean; omega) (by omega)
  have p10 : Transfer (93312+5668704*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (1572867+95551488*j) := pay _ (by unfold Clean; omega) (by omega)
  have p12 : Transfer (4718595+286654464*j) := pay _ (by unfold Clean; omega) (by omega)
  have p13 : Transfer (14155779+859963392*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (42467331+2579890176*j) := pay _ (by unfold Clean; omega) (by omega)
  have p15 : Transfer (15116544+918330048*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p16 : Transfer (424194300+25769803776*j) := by
    rw [show 424194300+25769803776*j=60+96*(4418690+268435456*j) by omega]
    apply ShadowRank1AtlasR1.row60_96
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r4_288L0 j) (r4_288R0 j) hx)
  have h1 := p1 (transport (r4_288L1 j) (r4_288R1 j) h0)
  have h2 := p2 (transport (r4_288L2 j) (r4_288R2 j) h1)
  have h3 := p3 (transport (r4_288L3 j) (r4_288R3 j) h2)
  have h4 := p4 (transport (r4_288L4 j) (r4_288R4 j) h3)
  have h5 := p5 (transport (r4_288L5 j) (r4_288R5 j) h4)
  have h6 := p6 (transport (r4_288L6 j) (r4_288R6 j) h5)
  have h7 := p7 (transport (r4_288L7 j) (r4_288R7 j) h6)
  have h8 := p8 (transport (r4_288L8 j) (r4_288R8 j) h7)
  have h9 := p9 (transport (r4_288L9 j) (r4_288R9 j) h8)
  have h10 := p10 (transport (r4_288L10 j) (r4_288R10 j) h9)
  have h11 := p11 (transport (r4_288L11 j) (r4_288R11 j) h10)
  have h12 := p12 (transport (r4_288L12 j) (r4_288R12 j) h11)
  have h13 := p13 (transport (r4_288L13 j) (r4_288R13 j) h12)
  have h14 := p14 (transport (r4_288L14 j) (r4_288R14 j) h13)
  have h15 := p15 (transport (r4_288L15 j) (r4_288R15 j) h14)
  have h16 := p16 (transport (r4_288L16 j) (r4_288R16 j) h15)
  exact transport (r4_288L17 j) (r4_288R17 j) h16

theorem row36_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^111*(2*(36+288*j)+1) → Transfer i) :
    Transfer (36+288*j) := by
  have p0 : Transfer (73+576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (589+4608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (4717+36864*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (50296+393216*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (429684+3359232*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (95484+746496*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (1767+13824*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (12555+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (4704+36864*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (7056+55296*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (2976+23328*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (5952+46656*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p12 : Transfer (12540+98304*j) := by
    rw [show 12540+98304*j=60+96*(130+1024*j) by omega]
    apply ShadowRank1AtlasR1.row60_96
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r36_288L0 j) (r36_288R0 j) hx)
  have h1 := p1 (transport (r36_288L1 j) (r36_288R1 j) h0)
  have h2 := p2 (transport (r36_288L2 j) (r36_288R2 j) h1)
  have h3 := p3 (transport (r36_288L3 j) (r36_288R3 j) h2)
  have h4 := p4 (transport (r36_288L4 j) (r36_288R4 j) h3)
  have h5 := p5 (transport (r36_288L5 j) (r36_288R5 j) h4)
  have h6 := p6 (transport (r36_288L6 j) (r36_288R6 j) h5)
  have h7 := p7 (transport (r36_288L7 j) (r36_288R7 j) h6)
  have h8 := p8 (transport (r36_288L8 j) (r36_288R8 j) h7)
  have h9 := p9 (transport (r36_288L9 j) (r36_288R9 j) h8)
  have h10 := p10 (transport (r36_288L10 j) (r36_288R10 j) h9)
  have h11 := p11 (transport (r36_288L11 j) (r36_288R11 j) h10)
  have h12 := p12 (transport (r36_288L12 j) (r36_288R12 j) h11)
  exact transport (r36_288L13 j) (r36_288R13 j) h12

theorem row388_1728 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^111*(2*(388+1728*j)+1) → Transfer i) :
    Transfer (388+1728*j) := by
  have p0 : Transfer (2764+12288*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (44232+196608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (37320+165888*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (12439+55296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (707680+3145728*j) := by
    rw [show 707680+3145728*j=352+384*(1842+8192*j) by omega]
    apply ShadowRank1AtlasR1.row352_384
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r388_1728L0 j) (r388_1728R0 j) hx)
  have h1 := p1 (transport (r388_1728L1 j) (r388_1728R1 j) h0)
  have h2 := p2 (transport (r388_1728L2 j) (r388_1728R2 j) h1)
  have h3 := p3 (transport (r388_1728L3 j) (r388_1728R3 j) h2)
  have h4 := p4 (transport (r388_1728L4 j) (r388_1728R4 j) h3)
  exact transport (r388_1728L5 j) (r388_1728R5 j) h4

theorem row1284_1728 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^109*(2*(1284+1728*j)+1) → Transfer i) :
    Transfer (1284+1728*j) := by
  have p0 : Transfer (146184+196608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (109635+147456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (123336+165888*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (18271+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (92500+124416*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (146172+196608*j) := by
    rw [show 146172+196608*j=60+96*(1522+2048*j) by omega]
    apply ShadowRank1AtlasR1.row60_96
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r1284_1728L0 j) (r1284_1728R0 j) hx)
  have h1 := p1 (transport (r1284_1728L1 j) (r1284_1728R1 j) h0)
  have h2 := p2 (transport (r1284_1728L2 j) (r1284_1728R2 j) h1)
  have h3 := p3 (transport (r1284_1728L3 j) (r1284_1728R3 j) h2)
  have h4 := p4 (transport (r1284_1728L4 j) (r1284_1728R4 j) h3)
  have h5 := p5 (transport (r1284_1728L5 j) (r1284_1728R5 j) h4)
  exact transport (r1284_1728L6 j) (r1284_1728R6 j) h5

theorem row64_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^114*(2*(64+1152*j)+1) → Transfer i) :
    Transfer (64+1152*j) := by
  have p0 : Transfer (172+3072*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (5529+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (66348+1179648*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (12439+221184*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (707680+12582912*j) := by
    rw [show 707680+12582912*j=352+384*(1842+32768*j) by omega]
    apply ShadowRank1AtlasR1.row352_384
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r64_1152L0 j) (r64_1152R0 j) hx)
  have h1 := p1 (transport (r64_1152L1 j) (r64_1152R1 j) h0)
  have h2 := p2 (transport (r64_1152L2 j) (r64_1152R2 j) h1)
  have h3 := p3 (transport (r64_1152L3 j) (r64_1152R3 j) h2)
  have h4 := p4 (transport (r64_1152L4 j) (r64_1152R4 j) h3)
  exact transport (r64_1152L5 j) (r64_1152R5 j) h4

end ShadowRank1AtlasR2
