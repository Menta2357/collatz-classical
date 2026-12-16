import Books21
import Rank21
import CollatzResidualBase0Rank0P53Phase13

namespace Phase21
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- The phase-13 domain with phase 21 and the independent phase 25 removed. -/
def Allowed (j : Nat) : Prop :=
  (Phase13.Allowed j ∧ j%2048≠21) ∧ j%2048≠25
def IH (a : Nat) : Prop :=
  ∀ j, Allowed j → 4096 * rank j < 729 * rank a → Transfer j
def Cut : Prop := ∀ j, Allowed j → Transfer j
def Exterior : Prop :=
  ∀ j, Phase13.Allowed j → j%2048≠21 → j%2048≠25 → Transfer j

theorem restrict (ext : Exterior) : Cut := by
  rintro j ⟨⟨old,n21⟩,n25⟩
  exact ext j old n21 n25

/-- Every inductive use stays at the original 21+2048*t. -/
theorem pay {a j : Nat} (ih : IH a) (flex : P53Flex.FlexSafe j)
    (off : PhaseSeven.Off j) (n941 : j%2048≠941) (n283 : j%2048≠283)
    (n13 : j%2048≠13) (n21 : j%2048≠21) (n25 : j%2048≠25)
    (e : AutoRank.Edge rows j a) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih j ⟨⟨⟨⟨P53Flex.uOfFlex flex ng direct fav,off,n941,n283⟩,n13⟩,n21⟩,n25⟩
    (contraction e)

/-- Uniform admission and rank for an affine source, with the origin fixed. -/
theorem source (t : Nat) (ih : IH (21+2048*t)) (b d : Nat)
    (ok : P53N17.Allowed b d)
    (n1075 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (n199 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (n7 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (n941 : b%Nat.gcd d 2048 ≠ 941%Nat.gcd d 2048)
    (n283 : b%Nat.gcd d 2048 ≠ 283%Nat.gcd d 2048)
    (n13 : b%Nat.gcd d 2048 ≠ 13%Nat.gcd d 2048)
    (n21 : b%Nat.gcd d 2048 ≠ 21%Nat.gcd d 2048)
    (n25 : b%Nat.gcd d 2048 ≠ 25%Nat.gcd d 2048)
    (mem : (⟨21,2048,b,d⟩ : Four.Row) ∈ newRows) :
    Transfer (b+d*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  exact pay ih (P53Flex.affineFlex b d t safe)
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
    (P53Three.affineAvoid n941) (P53Three.affineAvoid n283)
    (P53Three.affineAvoid n13) (P53Three.affineAvoid n21)
    (P53Three.affineAvoid n25) (newEdge mem t)

/-- Fourteen forward transfers and fifteen meetings, with physical X/Y books. -/
theorem oneChain (t : Nat) (ih : IH (21+2048*t)) : Transfer (21+2048*t) := by
  intro hx
  have x1 := (P53Three.meeting (p00 t) (p01 t)).mp hx
  have y1 := source t ih 2161 196608 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=0) rfl) x1
  have x2 := (P53Three.meeting (p02 t) (p03 t)).mp y1
  have y2 := source t ih 276697 25165824 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=1) rfl) x2
  have x3 := (P53Three.meeting (p04 t) (p05 t)).mp y2
  have y3 := source t ih 32829 2985984 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=2) rfl) x3
  have x4 := (P53Three.meeting (p06 t) (p07 t)).mp y3
  have y4 := source t ih 12967 1179648 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=3) rfl) x4
  have x5 := (P53Three.meeting (p08 t) (p09 t)).mp y4
  have y5 := source t ih 1617 147456 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=4) rfl) x5
  have x6 := (P53Three.meeting (p10 t) (p11 t)).mp y5
  have y6 := source t ih 14559 1327104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=5) rfl) x6
  have x7 := (P53Three.meeting (p12 t) (p13 t)).mp y6
  have y7 := source t ih 807 73728 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=6) rfl) x7
  have x8 := (P53Three.meeting (p14 t) (p15 t)).mp y7
  have y8 := source t ih 9693 884736 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=7) rfl) x8
  have x9 := (P53Three.meeting (p16 t) (p17 t)).mp y8
  have y9 := source t ih 1813 165888 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=8) rfl) x9
  have x10 := (P53Three.meeting (p18 t) (p19 t)).mp y9
  have y10 := source t ih 339 31104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=9) rfl) x10
  have x11 := (P53Three.meeting (p20 t) (p21 t)).mp y10
  have y11 := source t ih 265 24576 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=10) rfl) x11
  have x12 := (P53Three.meeting (p22 t) (p23 t)).mp y11
  have y12 := source t ih 16149 1492992 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=11) rfl) x12
  have x13 := (P53Three.meeting (p24 t) (p25 t)).mp y12
  have y13 := source t ih 153109 14155776 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=12) rfl) x13
  have x14 := (P53Three.meeting (p26 t) (p27 t)).mp y13
  have y14 := source t ih 17011 1572864 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=13) rfl) x14
  exact (P53Three.meeting (p28 t) (p29 t)).mp y14

theorem localTransfer (i : Nat) (phase : i%2048=21) (ih : IH i) : Transfer i := by
  have form : i=21+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact oneChain _ ih

theorem fromCut (ext : Cut) (i : Nat) (phase : i%2048=21) : Transfer i :=
  localTransfer i phase (fun j ok _ => ext j ok)

theorem transferFamily (ext : Exterior) (i : Nat) (phase : i%2048=21) : Transfer i :=
  fromCut (restrict ext) i phase

theorem ofStrictIH (i : Nat) (phase : i%2048=21)
    (ih : ∀ j, Allowed j → rank j < rank i → Transfer j) : Transfer i :=
  localTransfer i phase (fun j ok down => ih j ok (by omega))

theorem fresh21 :
    P53Weighted.Need 21 ∧
    ¬(CollatzResidualBase0Rank0P53Phase13.Prior 21 ∨ 21%2048=13) ∧
    21%2048=21 ∧ 21%2048≠25 := by
  obtain ⟨need,old⟩ := CollatzResidualBase0Rank0P53Phase13.pending21
  exact ⟨need,old,by decide,by decide⟩

end Phase21
