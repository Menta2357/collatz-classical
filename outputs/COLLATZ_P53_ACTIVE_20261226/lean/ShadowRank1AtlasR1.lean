import ShadowHistoricalEvenAtlas
import Base0Rank1Complete
namespace ShadowRank1AtlasR1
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

theorem row100_192 (j : Nat) : Transfer (100+192*j) := by
  intro hx
  exact transport (r100_192L0 j) (r100_192R0 j) hx

theorem row36_192 (j : Nat) : Transfer (36+192*j) := by
  intro hx
  exact transport (r36_192L0 j) (r36_192R0 j) hx

theorem row16_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^104*(2*(16+96*j)+1) → Transfer i) :
    Transfer (16+96*j) := by
  have p0 : Transfer (33+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (151+864*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (17260+98304*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (51781+294912*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (699051+3981312*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (2209344+12582912*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r16_96L0 j) (r16_96R0 j) hx)
  have h1 := p1 (transport (r16_96L1 j) (r16_96R1 j) h0)
  have h2 := p2 (transport (r16_96L2 j) (r16_96R2 j) h1)
  have h3 := p3 (transport (r16_96L3 j) (r16_96R3 j) h2)
  have h4 := p4 (transport (r16_96L4 j) (r16_96R4 j) h3)
  have h5 := p5 (transport (r16_96L5 j) (r16_96R5 j) h4)
  exact transport (r16_96L6 j) (r16_96R6 j) h5

theorem row60_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^102*(2*(60+96*j)+1) → Transfer i) :
    Transfer (60+96*j) := by
  have p0 : Transfer (121+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (2920+4608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (124600+196608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (118272+186624*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (420523+663552*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (1682091+2654208*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (1993588+3145728*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r60_96L0 j) (r60_96R0 j) hx)
  have h1 := p1 (transport (r60_96L1 j) (r60_96R1 j) h0)
  have h2 := p2 (transport (r60_96L2 j) (r60_96R2 j) h1)
  have h3 := p3 (transport (r60_96L3 j) (r60_96R3 j) h2)
  have h4 := p4 (transport (r60_96L4 j) (r60_96R4 j) h3)
  have h5 := p5 (transport (r60_96L5 j) (r60_96R5 j) h4)
  have h6 := p6 (transport (r60_96L6 j) (r60_96R6 j) h5)
  exact transport (r60_96L7 j) (r60_96R7 j) h6

theorem row160_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^96*(2*(160+384*j)+1) → Transfer i) :
    Transfer (160+384*j) := by
  have p0 : Transfer (120+288*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (82456+196608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (15456+36864*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r160_384L0 j) (r160_384R0 j) hx)
  have h1 := p1 (transport (r160_384L1 j) (r160_384R1 j) h0)
  have h2 := p2 (transport (r160_384L2 j) (r160_384R2 j) h1)
  exact transport (r160_384L3 j) (r160_384R3 j) h2

theorem row352_384 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^100*(2*(352+384*j)+1) → Transfer i) :
    Transfer (352+384*j) := by
  have p0 : Transfer (264+288*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (2823+3072*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (33880+36864*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (542088+589824*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (1829547+1990656*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (1736640+1889568*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (3473280+3779136*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (23129083+25165824*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (r352_384L0 j) (r352_384R0 j) hx)
  have h1 := p1 (transport (r352_384L1 j) (r352_384R1 j) h0)
  have h2 := p2 (transport (r352_384L2 j) (r352_384R2 j) h1)
  have h3 := p3 (transport (r352_384L3 j) (r352_384R3 j) h2)
  have h4 := p4 (transport (r352_384L4 j) (r352_384R4 j) h3)
  have h5 := p5 (transport (r352_384L5 j) (r352_384R5 j) h4)
  have h6 := p6 (transport (r352_384L6 j) (r352_384R6 j) h5)
  have h7 := p7 (transport (r352_384L7 j) (r352_384R7 j) h6)
  exact transport (r352_384L8 j) (r352_384R8 j) h7

theorem row196_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^113*(2*(196+288*j)+1) → Transfer i) :
    Transfer (196+288*j) := by
  have p0 : Transfer (393+576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (134392+196608*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (201588+294912*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p3 : Transfer (4197+6144*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (402984+589824*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p5 : Transfer (37776+55296*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (15936+23328*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (226648+331776*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p8 : Transfer (453292+663552*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p9 : Transfer (1813164+2654208*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p10 : Transfer (860544+1259712*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p11 : Transfer (7252651+10616832*j) := pay _ (by unfold Clean; omega) (by omega)
  have p12 : Transfer (3872448+5668704*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p13 : Transfer (65273859+95551488*j) := pay _ (by unfold Clean; omega) (by omega)
  have p14 : Transfer (195821571+286654464*j) := pay _ (by unfold Clean; omega) (by omega)
  have p15 : Transfer (587464707+859963392*j) := pay _ (by unfold Clean; omega) (by omega)
  have p16 : Transfer (1762394115+2579890176*j) := pay _ (by unfold Clean; omega) (by omega)
  have p17 : Transfer (627336576+918330048*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p18 : Transfer (17604063484+25769803776*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r196_288L0 j) (r196_288R0 j) hx)
  have h1 := p1 (transport (r196_288L1 j) (r196_288R1 j) h0)
  have h2 := p2 (transport (r196_288L2 j) (r196_288R2 j) h1)
  have h3 := p3 (transport (r196_288L3 j) (r196_288R3 j) h2)
  have h4 := p4 (transport (r196_288L4 j) (r196_288R4 j) h3)
  have h5 := p5 (transport (r196_288L5 j) (r196_288R5 j) h4)
  have h6 := p6 (transport (r196_288L6 j) (r196_288R6 j) h5)
  have h7 := p7 (transport (r196_288L7 j) (r196_288R7 j) h6)
  have h8 := p8 (transport (r196_288L8 j) (r196_288R8 j) h7)
  have h9 := p9 (transport (r196_288L9 j) (r196_288R9 j) h8)
  have h10 := p10 (transport (r196_288L10 j) (r196_288R10 j) h9)
  have h11 := p11 (transport (r196_288L11 j) (r196_288R11 j) h10)
  have h12 := p12 (transport (r196_288L12 j) (r196_288R12 j) h11)
  have h13 := p13 (transport (r196_288L13 j) (r196_288R13 j) h12)
  have h14 := p14 (transport (r196_288L14 j) (r196_288R14 j) h13)
  have h15 := p15 (transport (r196_288L15 j) (r196_288R15 j) h14)
  have h16 := p16 (transport (r196_288L16 j) (r196_288R16 j) h15)
  have h17 := p17 (transport (r196_288L17 j) (r196_288R17 j) h16)
  have h18 := p18 (transport (r196_288L18 j) (r196_288R18 j) h17)
  exact transport (r196_288L19 j) (r196_288R19 j) h18

theorem row228_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^97*(2*(228+288*j)+1) → Transfer i) :
    Transfer (228+288*j) := by
  have p0 : Transfer (2440+3072*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p1 : Transfer (10983+13824*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (78091+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (312328+393216*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p4 : Transfer (936981+1179648*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (18528+23328*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p6 : Transfer (37056+46656*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p7 : Transfer (78076+98304*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r228_288L0 j) (r228_288R0 j) hx)
  have h1 := p1 (transport (r228_288L1 j) (r228_288R1 j) h0)
  have h2 := p2 (transport (r228_288L2 j) (r228_288R2 j) h1)
  have h3 := p3 (transport (r228_288L3 j) (r228_288R3 j) h2)
  have h4 := p4 (transport (r228_288L4 j) (r228_288R4 j) h3)
  have h5 := p5 (transport (r228_288L5 j) (r228_288R5 j) h4)
  have h6 := p6 (transport (r228_288L6 j) (r228_288R6 j) h5)
  have h7 := p7 (transport (r228_288L7 j) (r228_288R7 j) h6)
  exact transport (r228_288L8 j) (r228_288R8 j) h7

theorem row1540_1728 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤2^97*(2*(1540+1728*j)+1) → Transfer i) :
    Transfer (1540+1728*j) := by
  have p0 : Transfer (43825+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (187200+209952*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  have p2 : Transfer (2804832+3145728*j) := by
    apply ShadowHistoricalEvenAtlas.bounded _ (by unfold ShadowHistoricalEvenAtlas.Covered; exact (Or.inl (by omega)))
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (r1540_1728L0 j) (r1540_1728R0 j) hx)
  have h1 := p1 (transport (r1540_1728L1 j) (r1540_1728R1 j) h0)
  have h2 := p2 (transport (r1540_1728L2 j) (r1540_1728R2 j) h1)
  exact transport (r1540_1728L3 j) (r1540_1728R3 j) h2

end ShadowRank1AtlasR1
