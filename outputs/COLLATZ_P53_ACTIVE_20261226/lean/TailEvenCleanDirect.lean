import TailEvenBoundedRecurrence
namespace TailEvenCleanDirect
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open P53Balance (newRank weights522)
open TailBudget (Slack)
-- Explicit finite frontier excluded from the actual historical odd leaves.
def Clean (i : Nat) : Prop :=
  i%2=1 ∧ i%3≠2 ∧ i%8192≠8191 ∧ i%32≠15 ∧ i%196608≠45
def BoundedClean (C a : Nat) : Prop :=
  (∀ i, Clean i → 2*i+1≤C*(2*a+1) → Transfer i) → Transfer a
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

theorem transfer12_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤19075*(2*(12+96*j)+1) → Transfer i) : Transfer (12+96*j) := by
  have p0 : Transfer (9+72*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (103+768*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (465+3456*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (8383+62208*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (134139+995328*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (238425+1769472*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (5587+41472*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (309+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (3303+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r12_96L0 j) (Base0Rank1_128.r12_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r12_96L1 j) (Base0Rank1_128.r12_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r12_96L2 j) (Base0Rank1_128.r12_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r12_96L3 j) (Base0Rank1_128.r12_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r12_96L4 j) (Base0Rank1_128.r12_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r12_96L5 j) (Base0Rank1_128.r12_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r12_96L6 j) (Base0Rank1_128.r12_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r12_96L7 j) (Base0Rank1_128.r12_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r12_96L8 j) (Base0Rank1_128.r12_96R8 j) h7)
  exact transport (Base0Rank1_128.r12_96L9 j) (Base0Rank1_128.r12_96R9 j) h8
#print axioms transfer12_96
theorem transfer24_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤7021*(2*(24+96*j)+1) → Transfer i) : Transfer (24+96*j) := by
  have p0 : Transfer (49+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (172005+663552*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (21499+82944*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (6361+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (50893+196608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (1341+5184*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (25441+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (128797+497664*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (76323+294912*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r24_96L0 j) (Base0Rank1_128.r24_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r24_96L1 j) (Base0Rank1_128.r24_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r24_96L2 j) (Base0Rank1_128.r24_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r24_96L3 j) (Base0Rank1_128.r24_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r24_96L4 j) (Base0Rank1_128.r24_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r24_96L5 j) (Base0Rank1_128.r24_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r24_96L6 j) (Base0Rank1_128.r24_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r24_96L7 j) (Base0Rank1_128.r24_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r24_96L8 j) (Base0Rank1_128.r24_96R8 j) h7)
  exact transport (Base0Rank1_128.r24_96L9 j) (Base0Rank1_128.r24_96R9 j) h8
#print axioms transfer24_96
theorem transfer40_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤4652*(2*(40+96*j)+1) → Transfer i) : Transfer (40+96*j) := by
  have p0 : Transfer (81+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (188389+442368*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (23547+55296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (31389+73728*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (41851+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (20923+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (41817+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (979+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r40_96L0 j) (Base0Rank1_128.r40_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r40_96L1 j) (Base0Rank1_128.r40_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r40_96L2 j) (Base0Rank1_128.r40_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r40_96L3 j) (Base0Rank1_128.r40_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r40_96L4 j) (Base0Rank1_128.r40_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r40_96L5 j) (Base0Rank1_128.r40_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r40_96L6 j) (Base0Rank1_128.r40_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r40_96L7 j) (Base0Rank1_128.r40_96R7 j) h6)
  exact transport (Base0Rank1_128.r40_96L8 j) (Base0Rank1_128.r40_96R8 j) h7
#print axioms transfer40_96
theorem transfer52_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤3492*(2*(52+96*j)+1) → Transfer i) : Transfer (52+96*j) := by
  have p0 : Transfer (2545+4608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (20365+36864*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (183291+331776*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (40725+73728*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (7635+13824*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (211+384*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r52_96L0 j) (Base0Rank1_128.r52_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r52_96L1 j) (Base0Rank1_128.r52_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r52_96L2 j) (Base0Rank1_128.r52_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r52_96L3 j) (Base0Rank1_128.r52_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r52_96L4 j) (Base0Rank1_128.r52_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r52_96L5 j) (Base0Rank1_128.r52_96R5 j) h4)
  exact transport (Base0Rank1_128.r52_96L6 j) (Base0Rank1_128.r52_96R6 j) h5
#print axioms transfer52_96
theorem transfer76_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤258*(2*(76+96*j)+1) → Transfer i) : Transfer (76+96*j) := by
  have p0 : Transfer (57+72*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (615+768*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (2461+3072*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (1845+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (19687+24576*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r76_96L0 j) (Base0Rank1Complete.r76_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r76_96L1 j) (Base0Rank1Complete.r76_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r76_96L2 j) (Base0Rank1Complete.r76_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1Complete.r76_96L3 j) (Base0Rank1Complete.r76_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1Complete.r76_96L4 j) (Base0Rank1Complete.r76_96R4 j) h3)
  exact transport (Base0Rank1Complete.r76_96L5 j) (Base0Rank1Complete.r76_96R5 j) h4
#print axioms transfer76_96
theorem transfer84_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤3478*(2*(84+96*j)+1) → Transfer i) : Transfer (84+96*j) := by
  have p0 : Transfer (4081+4608*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (32653+36864*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (293883+331776*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (65301+73728*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (12243+13824*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (339+384*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r84_96L0 j) (Base0Rank1_128.r84_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r84_96L1 j) (Base0Rank1_128.r84_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r84_96L2 j) (Base0Rank1_128.r84_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r84_96L3 j) (Base0Rank1_128.r84_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r84_96L4 j) (Base0Rank1_128.r84_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r84_96L5 j) (Base0Rank1_128.r84_96R5 j) h4)
  exact transport (Base0Rank1_128.r84_96L6 j) (Base0Rank1_128.r84_96R6 j) h5
#print axioms transfer84_96
theorem transfer88_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤6943*(2*(88+96*j)+1) → Transfer i) : Transfer (88+96*j) := by
  have p0 : Transfer (177+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (614373+663552*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (76795+82944*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (68253+73728*j) := pay _ (by unfold Clean; omega) (by omega)
  have p4 : Transfer (91003+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p5 : Transfer (45499+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p6 : Transfer (90969+98304*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (2131+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r88_96L0 j) (Base0Rank1_128.r88_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r88_96L1 j) (Base0Rank1_128.r88_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r88_96L2 j) (Base0Rank1_128.r88_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r88_96L3 j) (Base0Rank1_128.r88_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r88_96L4 j) (Base0Rank1_128.r88_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r88_96L5 j) (Base0Rank1_128.r88_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r88_96L6 j) (Base0Rank1_128.r88_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r88_96L7 j) (Base0Rank1_128.r88_96R7 j) h6)
  exact transport (Base0Rank1_128.r88_96L8 j) (Base0Rank1_128.r88_96R8 j) h7
#print axioms transfer88_96
theorem transfer72_96 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤14285965*(2*(72+96*j)+1) → Transfer i) : Transfer (72+96*j) := by
  have p0 : Transfer (145+192*j) := pay _ (by unfold Clean; omega) (by omega)
  have p1 : Transfer (335845+442368*j) := pay _ (by unfold Clean; omega) (by omega)
  have p2 : Transfer (41979+55296*j) := pay _ (by unfold Clean; omega) (by omega)
  have p3 : Transfer (3496+4608*j) := by
    rw [show 3496+4608*j=40+96*(36+48*j) by omega]
    apply transfer40_96 (36+48*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p4 : Transfer (149176+196608*j) := by
    rw [show 149176+196608*j=88+96*(1553+2048*j) by omega]
    apply transfer88_96 (1553+2048*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p5 : Transfer (223764+294912*j) := by
    rw [show 223764+294912*j=84+96*(2330+3072*j) by omega]
    apply transfer84_96 (2330+3072*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p6 : Transfer (37293+49152*j) := pay _ (by unfold Clean; omega) (by omega)
  have p7 : Transfer (167821+221184*j) := pay _ (by unfold Clean; omega) (by omega)
  have p8 : Transfer (1510395+1990656*j) := pay _ (by unfold Clean; omega) (by omega)
  have p9 : Transfer (15732+20736*j) := by
    rw [show 15732+20736*j=84+96*(163+216*j) by omega]
    apply transfer84_96 (163+216*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p10 : Transfer (1747+2304*j) := pay _ (by unfold Clean; omega) (by omega)
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r72_96L0 j) (Base0Rank1_128.r72_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r72_96L1 j) (Base0Rank1_128.r72_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r72_96L2 j) (Base0Rank1_128.r72_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r72_96L3 j) (Base0Rank1_128.r72_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r72_96L4 j) (Base0Rank1_128.r72_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r72_96L5 j) (Base0Rank1_128.r72_96R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r72_96L6 j) (Base0Rank1_128.r72_96R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r72_96L7 j) (Base0Rank1_128.r72_96R7 j) h6)
  have h8 := p8 (transport (Base0Rank1_128.r72_96L8 j) (Base0Rank1_128.r72_96R8 j) h7)
  have h9 := p9 (transport (Base0Rank1_128.r72_96L9 j) (Base0Rank1_128.r72_96R9 j) h8)
  have h10 := p10 (transport (Base0Rank1_128.r72_96L10 j) (Base0Rank1_128.r72_96R10 j) h9)
  exact transport (Base0Rank1_128.r72_96L11 j) (Base0Rank1_128.r72_96R11 j) h10
#print axioms transfer72_96
theorem failure (B C outer a : Nat)
    (s : Slack (B*(2^36*C)) outer a) (rule : BoundedClean C a)
    (bad : ¬ Transfer a) : ∃ i, Clean i ∧ Slack B outer i ∧ ¬Transfer i := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply rule
  intro i clean bound
  apply Classical.byContradiction
  intro bi
  apply no
  refine ⟨i,clean,?_,bi⟩
  have q := Nat.mul_le_mul_left (4096*B) (TailEvenBoundedFailure.price C a i bound)
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using q) s
#print axioms failure
end TailEvenCleanDirect
