import TailEvenCleanDirect
import Base0Q12H3EvenExtension
namespace TailEvenCleanMore
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem transfer112_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤50952*(2*(112+288*j)+1) → Transfer i) : Transfer (112+288*j) := by
  have p0 : Transfer (300+768*j) := by
    rw [show 300+768*j=12+96*(3+8*j) by omega]
    apply TailEvenCleanDirect.transfer12_96 (3+8*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r112_288L0 j) (Base0Q12H3EvenStage2Rest.r112_288R0 j) hx)
  exact transport (Base0Q12H3EvenStage2Rest.r112_288L1 j) (Base0Q12H3EvenStage2Rest.r112_288R1 j) h0
#print axioms transfer112_288
theorem transfer208_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤689*(2*(208+288*j)+1) → Transfer i) : Transfer (208+288*j) := by
  have p0 : Transfer (556+768*j) := by
    rw [show 556+768*j=76+96*(5+8*j) by omega]
    apply TailEvenCleanDirect.transfer76_96 (5+8*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r208_288L0 j) (Base0Q12H3EvenStage2Rest.r208_288R0 j) hx)
  exact transport (Base0Q12H3EvenStage2Rest.r208_288L1 j) (Base0Q12H3EvenStage2Rest.r208_288R1 j) h0
#print axioms transfer208_288
theorem transfer28_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤693*(2*(28+288*j)+1) → Transfer i) : Transfer (28+288*j) := by
  have p0 : Transfer (76+768*j) := by
    rw [show 76+768*j=76+96*(0+8*j) by omega]
    apply TailEvenCleanDirect.transfer76_96 (0+8*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r28_288L0 j) (Base0Q12H3EvenStage2Rest.r28_288R0 j) hx)
  exact transport (Base0Q12H3EvenStage2Rest.r28_288L1 j) (Base0Q12H3EvenStage2Rest.r28_288R1 j) h0
#print axioms transfer28_288
theorem transfer220_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤50910*(2*(220+288*j)+1) → Transfer i) : Transfer (220+288*j) := by
  have p0 : Transfer (588+768*j) := by
    rw [show 588+768*j=12+96*(6+8*j) by omega]
    apply TailEvenCleanDirect.transfer12_96 (6+8*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r220_288L0 j) (Base0Q12H3EvenStage2Rest.r220_288R0 j) hx)
  exact transport (Base0Q12H3EvenStage2Rest.r220_288L1 j) (Base0Q12H3EvenStage2Rest.r220_288R1 j) h0
#print axioms transfer220_288
theorem transfer48_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤224879*(2*(48+288*j)+1) → Transfer i) : Transfer (48+288*j) := by
  have p0 : Transfer (97+576*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (2344+13824*j) := by
    rw [show 2344+13824*j=40+96*(24+144*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (24+144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p2 : Transfer (2083+12288*j) := pay _ (by unfold Clean;omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r48_288L0 j) (Base0Q12H3EvenStage2Rest.r48_288R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenStage2Rest.r48_288L1 j) (Base0Q12H3EvenStage2Rest.r48_288R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenStage2Rest.r48_288L2 j) (Base0Q12H3EvenStage2Rest.r48_288R2 j) h1)
  exact transport (Base0Q12H3EvenStage2Rest.r48_288L3 j) (Base0Q12H3EvenStage2Rest.r48_288R3 j) h2
#print axioms transfer48_288
theorem transfer240_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤223616*(2*(240+288*j)+1) → Transfer i) : Transfer (240+288*j) := by
  have p0 : Transfer (481+576*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (11560+13824*j) := by
    rw [show 11560+13824*j=40+96*(120+144*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (120+144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p2 : Transfer (10275+12288*j) := pay _ (by unfold Clean;omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r240_288L0 j) (Base0Q12H3EvenStage2Rest.r240_288R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenStage2Rest.r240_288L1 j) (Base0Q12H3EvenStage2Rest.r240_288R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenStage2Rest.r240_288L2 j) (Base0Q12H3EvenStage2Rest.r240_288R2 j) h1)
  exact transport (Base0Q12H3EvenStage2Rest.r240_288L3 j) (Base0Q12H3EvenStage2Rest.r240_288R3 j) h2
#print axioms transfer240_288
theorem transfer60_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤224565*(2*(60+288*j)+1) → Transfer i) : Transfer (60+288*j) := by
  have p0 : Transfer (121+576*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (2920+13824*j) := by
    rw [show 2920+13824*j=40+96*(30+144*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (30+144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p2 : Transfer (2595+12288*j) := pay _ (by unfold Clean;omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r60_288L0 j) (Base0Q12H3EvenStage2Rest.r60_288R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenStage2Rest.r60_288L1 j) (Base0Q12H3EvenStage2Rest.r60_288R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenStage2Rest.r60_288L2 j) (Base0Q12H3EvenStage2Rest.r60_288R2 j) h1)
  exact transport (Base0Q12H3EvenStage2Rest.r60_288L3 j) (Base0Q12H3EvenStage2Rest.r60_288R3 j) h2
#print axioms transfer60_288
theorem transfer156_288 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤172*(2*(156+288*j)+1) → Transfer i) : Transfer (156+288*j) := by
  have p0 : Transfer (313+576*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (26769+49152*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (6691+12288*j) := pay _ (by unfold Clean;omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r156_288L0 j) (Base0Q12H3EvenStage2Rest.r156_288R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenStage2Rest.r156_288L1 j) (Base0Q12H3EvenStage2Rest.r156_288R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenStage2Rest.r156_288L2 j) (Base0Q12H3EvenStage2Rest.r156_288R2 j) h1)
  exact transport (Base0Q12H3EvenStage2Rest.r156_288L3 j) (Base0Q12H3EvenStage2Rest.r156_288R3 j) h2
#print axioms transfer156_288
theorem transfer480_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤15731*(2*(480+768*j)+1) → Transfer i) : Transfer (480+768*j) := by
  have p0 : Transfer (721+1152*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (12991+20736*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (207867+331776*j) := pay _ (by unfold Clean;omega) (by omega)
  have p3 : Transfer (2164+3456*j) := by
    rw [show 2164+3456*j=52+96*(22+36*j) by omega]
    apply TailEvenCleanDirect.transfer52_96 (22+36*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r480_768L0 j) (Base0Q12H3EvenStage2Rest.r480_768R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenStage2Rest.r480_768L1 j) (Base0Q12H3EvenStage2Rest.r480_768R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenStage2Rest.r480_768L2 j) (Base0Q12H3EvenStage2Rest.r480_768R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenStage2Rest.r480_768L3 j) (Base0Q12H3EvenStage2Rest.r480_768R3 j) h2)
  exact transport (Base0Q12H3EvenStage2Rest.r480_768L4 j) (Base0Q12H3EvenStage2Rest.r480_768R4 j) h3
#print axioms transfer480_768
theorem transfer672_768 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤16190672*(2*(672+768*j)+1) → Transfer i) : Transfer (672+768*j) := by
  have p0 : Transfer (504+576*j) := by
    rw [show 504+576*j=24+96*(5+6*j) by omega]
    apply TailEvenCleanDirect.transfer24_96 (5+6*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p1 : Transfer (1550808+1769472*j) := by
    rw [show 1550808+1769472*j=24+96*(16154+18432*j) by omega]
    apply TailEvenCleanDirect.transfer24_96 (16154+18432*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p2 : Transfer (129228+147456*j) := by
    rw [show 129228+147456*j=12+96*(1346+1536*j) by omega]
    apply TailEvenCleanDirect.transfer12_96 (1346+1536*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenStage2Rest.r672_768L0 j) (Base0Q12H3EvenStage2Rest.r672_768R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenStage2Rest.r672_768L1 j) (Base0Q12H3EvenStage2Rest.r672_768R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenStage2Rest.r672_768L2 j) (Base0Q12H3EvenStage2Rest.r672_768R2 j) h1)
  exact transport (Base0Q12H3EvenStage2Rest.r672_768L3 j) (Base0Q12H3EvenStage2Rest.r672_768R3 j) h2
#print axioms transfer672_768
theorem transfer432_864 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤50598987*(2*(432+864*j)+1) → Transfer i) : Transfer (432+864*j) := by
  have p0 : Transfer (865+1728*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (6925+13824*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (3151960+6291456*j) := by
    rw [show 3151960+6291456*j=88+96*(32832+65536*j) by omega]
    apply TailEvenCleanDirect.transfer88_96 (32832+65536*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenBasesRest.r432_864L0 j) (Base0Q12H3EvenBasesRest.r432_864R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenBasesRest.r432_864L1 j) (Base0Q12H3EvenBasesRest.r432_864R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenBasesRest.r432_864L2 j) (Base0Q12H3EvenBasesRest.r432_864R2 j) h1)
  exact transport (Base0Q12H3EvenBasesRest.r432_864L3 j) (Base0Q12H3EvenBasesRest.r432_864R3 j) h2
#print axioms transfer432_864
theorem transfer192_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤19479695223*(2*(192+1152*j)+1) → Transfer i) : Transfer (192+1152*j) := by
  have p0 : Transfer (385+2304*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (32917+196608*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (32904+196608*j) := by
    rw [show 32904+196608*j=72+96*(342+2048*j) by omega]
    apply TailEvenCleanDirect.transfer72_96 (342+2048*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p3 : Transfer (20821+124416*j) := pay _ (by unfold Clean;omega) (by omega)
  have p4 : Transfer (197416+1179648*j) := by
    rw [show 197416+1179648*j=40+96*(2056+12288*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (2056+12288*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p5 : Transfer (296124+1769472*j) := by
    rw [show 296124+1769472*j=60+288*(1028+6144*j) by omega]
    apply transfer60_288 (1028+6144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p6 : Transfer (107937765+644972544*j) := pay _ (by unfold Clean;omega) (by omega)
  have p7 : Transfer (1078160244+6442450944*j) := by
    rw [show 1078160244+6442450944*j=84+96*(11230835+67108864*j) by omega]
    apply TailEvenCleanDirect.transfer84_96 (11230835+67108864*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenBasesRest.r192_1152L0 j) (Base0Q12H3EvenBasesRest.r192_1152R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenBasesRest.r192_1152L1 j) (Base0Q12H3EvenBasesRest.r192_1152R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenBasesRest.r192_1152L2 j) (Base0Q12H3EvenBasesRest.r192_1152R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenBasesRest.r192_1152L3 j) (Base0Q12H3EvenBasesRest.r192_1152R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenBasesRest.r192_1152L4 j) (Base0Q12H3EvenBasesRest.r192_1152R4 j) h3)
  have h5 := p5 (transport (Base0Q12H3EvenBasesRest.r192_1152L5 j) (Base0Q12H3EvenBasesRest.r192_1152R5 j) h4)
  have h6 := p6 (transport (Base0Q12H3EvenBasesRest.r192_1152L6 j) (Base0Q12H3EvenBasesRest.r192_1152R6 j) h5)
  have h7 := p7 (transport (Base0Q12H3EvenBasesRest.r192_1152L7 j) (Base0Q12H3EvenBasesRest.r192_1152R7 j) h6)
  exact transport (Base0Q12H3EvenBasesRest.r192_1152L8 j) (Base0Q12H3EvenBasesRest.r192_1152R8 j) h7
#print axioms transfer192_1152
theorem transfer960_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤19534577170*(2*(960+1152*j)+1) → Transfer i) : Transfer (960+1152*j) := by
  have p0 : Transfer (1921+2304*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (163989+196608*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (40993+49152*j) := pay _ (by unfold Clean;omega) (by omega)
  have p3 : Transfer (983848+1179648*j) := by
    rw [show 983848+1179648*j=40+96*(10248+12288*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (10248+12288*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p4 : Transfer (1475772+1769472*j) := by
    rw [show 1475772+1769472*j=60+288*(5124+6144*j) by omega]
    apply transfer60_288 (5124+6144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p5 : Transfer (537919461+644972544*j) := pay _ (by unfold Clean;omega) (by omega)
  have p6 : Transfer (5373127540+6442450944*j) := by
    rw [show 5373127540+6442450944*j=52+96*(55970078+67108864*j) by omega]
    apply TailEvenCleanDirect.transfer52_96 (55970078+67108864*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenBasesRest.r960_1152L0 j) (Base0Q12H3EvenBasesRest.r960_1152R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenBasesRest.r960_1152L1 j) (Base0Q12H3EvenBasesRest.r960_1152R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenBasesRest.r960_1152L2 j) (Base0Q12H3EvenBasesRest.r960_1152R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenBasesRest.r960_1152L3 j) (Base0Q12H3EvenBasesRest.r960_1152R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenBasesRest.r960_1152L4 j) (Base0Q12H3EvenBasesRest.r960_1152R4 j) h3)
  have h5 := p5 (transport (Base0Q12H3EvenBasesRest.r960_1152L5 j) (Base0Q12H3EvenBasesRest.r960_1152R5 j) h4)
  have h6 := p6 (transport (Base0Q12H3EvenBasesRest.r960_1152L6 j) (Base0Q12H3EvenBasesRest.r960_1152R6 j) h5)
  exact transport (Base0Q12H3EvenBasesRest.r960_1152L7 j) (Base0Q12H3EvenBasesRest.r960_1152R7 j) h6
#print axioms transfer960_1152
theorem transfer28_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤88819854501*(2*(28+96*j)+1) → Transfer i) : Transfer (28+96*j) := by
  have p0 : Transfer (57+192*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (1384+4608*j) := by
    rw [show 1384+4608*j=40+96*(14+48*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (14+48*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p2 : Transfer (1845+6144*j) := pay _ (by unfold Clean;omega) (by omega)
  have p3 : Transfer (177192+589824*j) := by
    rw [show 177192+589824*j=72+96*(1845+6144*j) by omega]
    apply TailEvenCleanDirect.transfer72_96 (1845+6144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p4 : Transfer (199339+663552*j) := pay _ (by unfold Clean;omega) (by omega)
  have p5 : Transfer (797355+2654208*j) := pay _ (by unfold Clean;omega) (by omega)
  have p6 : Transfer (945012+3145728*j) := by
    rw [show 945012+3145728*j=84+96*(9843+32768*j) by omega]
    apply TailEvenCleanDirect.transfer84_96 (9843+32768*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenExtension.r28_96L0 j) (Base0Q12H3EvenExtension.r28_96R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenExtension.r28_96L1 j) (Base0Q12H3EvenExtension.r28_96R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenExtension.r28_96L2 j) (Base0Q12H3EvenExtension.r28_96R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenExtension.r28_96L3 j) (Base0Q12H3EvenExtension.r28_96R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenExtension.r28_96L4 j) (Base0Q12H3EvenExtension.r28_96R4 j) h3)
  have h5 := p5 (transport (Base0Q12H3EvenExtension.r28_96L5 j) (Base0Q12H3EvenExtension.r28_96R5 j) h4)
  have h6 := p6 (transport (Base0Q12H3EvenExtension.r28_96L6 j) (Base0Q12H3EvenExtension.r28_96R6 j) h5)
  exact transport (Base0Q12H3EvenExtension.r28_96L7 j) (Base0Q12H3EvenExtension.r28_96R7 j) h6
#print axioms transfer28_96
theorem transfer48_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤60432396990660*(2*(48+96*j)+1) → Transfer i) : Transfer (48+96*j) := by
  have p0 : Transfer (97+192*j) := pay _ (by unfold Clean;omega) (by omega)
  have p1 : Transfer (781+1536*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (100056+196608*j) := by
    rw [show 100056+196608*j=24+96*(1042+2048*j) by omega]
    apply TailEvenCleanDirect.transfer24_96 (1042+2048*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p3 : Transfer (72941541+143327232*j) := pay _ (by unfold Clean;omega) (by omega)
  have p4 : Transfer (12982027+25509168*j) := pay _ (by unfold Clean;omega) (by omega)
  have p5 : Transfer (553899849+1088391168*j) := pay _ (by unfold Clean;omega) (by omega)
  have p6 : Transfer (839338847092+1649267441664*j) := by
    rw [show 839338847092+1649267441664*j=52+96*(8743112990+17179869184*j) by omega]
    apply TailEvenCleanDirect.transfer52_96 (8743112990+17179869184*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenExtension.r48_96L0 j) (Base0Q12H3EvenExtension.r48_96R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenExtension.r48_96L1 j) (Base0Q12H3EvenExtension.r48_96R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenExtension.r48_96L2 j) (Base0Q12H3EvenExtension.r48_96R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenExtension.r48_96L3 j) (Base0Q12H3EvenExtension.r48_96R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenExtension.r48_96L4 j) (Base0Q12H3EvenExtension.r48_96R4 j) h3)
  have h5 := p5 (transport (Base0Q12H3EvenExtension.r48_96L5 j) (Base0Q12H3EvenExtension.r48_96R5 j) h4)
  have h6 := p6 (transport (Base0Q12H3EvenExtension.r48_96L6 j) (Base0Q12H3EvenExtension.r48_96R6 j) h5)
  exact transport (Base0Q12H3EvenExtension.r48_96L7 j) (Base0Q12H3EvenExtension.r48_96R7 j) h6
#print axioms transfer48_96
theorem transfer132_1728 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤1374094196*(2*(132+1728*j)+1) → Transfer i) : Transfer (132+1728*j) := by
  have p0 : Transfer (15112+196608*j) := by
    rw [show 15112+196608*j=40+96*(157+2048*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (157+2048*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p1 : Transfer (11331+147456*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (12744+165888*j) := by
    rw [show 12744+165888*j=72+96*(132+1728*j) by omega]
    apply TailEvenCleanDirect.transfer72_96 (132+1728*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p3 : Transfer (3775+49152*j) := pay _ (by unfold Clean;omega) (by omega)
  have p4 : Transfer (60411+786432*j) := pay _ (by unfold Clean;omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenExtension.r132_1728L0 j) (Base0Q12H3EvenExtension.r132_1728R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenExtension.r132_1728L1 j) (Base0Q12H3EvenExtension.r132_1728R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenExtension.r132_1728L2 j) (Base0Q12H3EvenExtension.r132_1728R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenExtension.r132_1728L3 j) (Base0Q12H3EvenExtension.r132_1728R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenExtension.r132_1728L4 j) (Base0Q12H3EvenExtension.r132_1728R4 j) h3)
  exact transport (Base0Q12H3EvenExtension.r132_1728L5 j) (Base0Q12H3EvenExtension.r132_1728R5 j) h4
#print axioms transfer132_1728
theorem transfer708_1728 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤5245777728*(2*(708+1728*j)+1) → Transfer i) : Transfer (708+1728*j) := by
  have p0 : Transfer (20152+49152*j) := by
    rw [show 20152+49152*j=88+96*(209+512*j) by omega]
    apply TailEvenCleanDirect.transfer88_96 (209+512*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p1 : Transfer (30228+73728*j) := by
    rw [show 30228+73728*j=84+96*(314+768*j) by omega]
    apply TailEvenCleanDirect.transfer84_96 (314+768*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p2 : Transfer (10075+24576*j) := pay _ (by unfold Clean;omega) (by omega)
  have p3 : Transfer (241816+589824*j) := by
    rw [show 241816+589824*j=88+96*(2518+6144*j) by omega]
    apply TailEvenCleanDirect.transfer88_96 (2518+6144*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p4 : Transfer (229536+559872*j) := by
    rw [show 229536+559872*j=672+768*(298+729*j) by omega]
    apply transfer672_768 (298+729*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p5 : Transfer (322420+786432*j) := by
    rw [show 322420+786432*j=52+96*(3358+8192*j) by omega]
    apply TailEvenCleanDirect.transfer52_96 (3358+8192*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenExtension.r708_1728L0 j) (Base0Q12H3EvenExtension.r708_1728R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenExtension.r708_1728L1 j) (Base0Q12H3EvenExtension.r708_1728R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenExtension.r708_1728L2 j) (Base0Q12H3EvenExtension.r708_1728R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenExtension.r708_1728L3 j) (Base0Q12H3EvenExtension.r708_1728R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenExtension.r708_1728L4 j) (Base0Q12H3EvenExtension.r708_1728R4 j) h3)
  have h5 := p5 (transport (Base0Q12H3EvenExtension.r708_1728L5 j) (Base0Q12H3EvenExtension.r708_1728R5 j) h4)
  exact transport (Base0Q12H3EvenExtension.r708_1728L6 j) (Base0Q12H3EvenExtension.r708_1728R6 j) h5
#print axioms transfer708_1728
end TailEvenCleanMore
