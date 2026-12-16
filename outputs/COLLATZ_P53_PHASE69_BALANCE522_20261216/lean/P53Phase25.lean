import P53Phase25Books
import P53Rank289
import CollatzResidualBase0Rank0P53Phase13

namespace P53Phase25
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53SevenE199 (Prior Added)
open P53Three (U)
open P53Phase25Books
open P53Rank289 (rank rows rows25 contraction edge25)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Allowed (j : Nat) : Prop := Phase13.Allowed j ∧ j%2048≠21 ∧ j%2048≠25
def IH (a : Nat) : Prop :=
  ∀ j, Allowed j → 4096*rank j < 729*rank a → Transfer j
def Cut : Prop := ∀ j, Allowed j → Transfer j
def Exterior : Prop :=
  ∀ j, P53Weighted.Need j → ¬(Prior j ∨ Added j) →
    j%2048≠13 → j%2048≠21 → j%2048≠25 → Transfer j

theorem restrict (ext : Exterior) : Cut := by
  rintro j ⟨⟨⟨hu,⟨n3,n341,n1075,n199,n7⟩,n941,n283⟩,n13⟩,n21,n25⟩
  apply ext _ hu.1 _ n13 n21 n25
  exact fun h => h.elim (PhaseSeven.avoidsParent hu n3 n341 n1075)
    (fun h' => h'.elim n7 n199)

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
  exact ih j ⟨⟨⟨P53Flex.uOfFlex flex ng direct fav,off,n941,n283⟩,n13⟩,n21,n25⟩ (contraction e)

theorem source (t : Nat) (ih : IH (25+2048*t)) (b d : Nat)
    (ok : P53N17.Allowed b d)
    (n1075 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (n199 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (n7 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (n941 : b%Nat.gcd d 2048 ≠ 941%Nat.gcd d 2048)
    (n283 : b%Nat.gcd d 2048 ≠ 283%Nat.gcd d 2048)
    (n13 : b%Nat.gcd d 2048 ≠ 13%Nat.gcd d 2048)
    (n21 : b%Nat.gcd d 2048 ≠ 21%Nat.gcd d 2048)
    (n25 : b%Nat.gcd d 2048 ≠ 25%Nat.gcd d 2048)
    (mem : (⟨25,2048,b,d⟩ : Four.Row) ∈ rows25) :
    Transfer (b+d*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  exact pay ih (P53Flex.affineFlex b d t safe)
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
    (P53Three.affineAvoid n941) (P53Three.affineAvoid n283)
    (P53Three.affineAvoid n13) (P53Three.affineAvoid n21)
    (P53Three.affineAvoid n25) (edge25 _ mem t)

theorem oneChain (t : Nat) (ih : IH (25+2048*t)) : Transfer (25+2048*t) := by
  intro hx
  have x1 := (P53Three.meeting (p00 t) (p01 t)).mp hx
  have y1 := source t ih 985 73728 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=0) rfl) x1
  have x2 := (P53Three.meeting (p02 t) (p03 t)).mp y1
  have y2 := source t ih 4435 331776 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=1) rfl) x2
  have x3 := (P53Three.meeting (p04 t) (p05 t)).mp y2
  have y3 := source t ih 10507 786432 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=2) rfl) x3
  have x4 := (P53Three.meeting (p06 t) (p07 t)).mp y3
  have y4 := source t ih 166873 12582912 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=3) rfl) x4
  have x5 := (P53Three.meeting (p08 t) (p09 t)).mp y4
  have y5 := source t ih 2534395 191102976 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=4) rfl) x5
  have x6 := (P53Three.meeting (p10 t) (p11 t)).mp y5
  have y6 := source t ih 26397 1990656 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=5) rfl) x6
  have x7 := (P53Three.meeting (p12 t) (p13 t)).mp y6
  have y7 := source t ih 11731 884736 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=6) rfl) x7
  have x8 := (P53Three.meeting (p14 t) (p15 t)).mp y7
  have y8 := source t ih 157 12288 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=7) rfl) x8
  have x9 := (P53Three.meeting (p16 t) (p17 t)).mp y8
  have y9 := source t ih 265 20736 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=8) rfl) x9
  have x10 := (P53Three.meeting (p18 t) (p19 t)).mp y9
  have y10 := source t ih 20155 1572864 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=9) rfl) x10
  have x11 := (P53Three.meeting (p20 t) (p21 t)).mp y10
  have y11 := source t ih 5035 393216 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=10) rfl) x11
  have x12 := (P53Three.meeting (p22 t) (p23 t)).mp y11
  have y12 := source t ih 322225 25165824 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=11) rfl) x12
  have x13 := (P53Three.meeting (p24 t) (p25 t)).mp y12
  have y13 := source t ih 50973 3981312 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=12) rfl) x13
  have x14 := (P53Three.meeting (p26 t) (p27 t)).mp y13
  have y14 := source t ih 60411 4718592 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=13) rfl) x14
  have x15 := (P53Three.meeting (p28 t) (p29 t)).mp y14
  have y15 := source t ih 1857 147456 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=14) rfl) x15
  have x16 := (P53Three.meeting (p30 t) (p31 t)).mp y15
  have y16 := source t ih 9907 786432 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=15) rfl) x16
  have x17 := (P53Three.meeting (p32 t) (p33 t)).mp y16
  have y17 := source t ih 4179 331776 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=16) rfl) x17
  exact (P53Three.meeting (p34 t) (p35 t)).mp y17

theorem localTransfer (i : Nat) (phase : i%2048=25) (ih : IH i) : Transfer i := by
  have form : i=25+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact oneChain _ ih

theorem fromCut (ext : Cut) (i : Nat) (phase : i%2048=25) : Transfer i :=
  localTransfer i phase (fun j ok _ => ext j ok)

theorem transferFamily (ext : Exterior) (i : Nat) (phase : i%2048=25) : Transfer i :=
  fromCut (restrict ext) i phase

theorem ofStrictIH (i : Nat) (phase : i%2048=25)
    (ih : ∀ j, Allowed j → rank j < rank i → Transfer j) : Transfer i :=
  localTransfer i phase (fun j ok down => ih j ok (by omega))

theorem fromInterface
    (src : ∀ j, Phase13.Allowed j → j%2048≠21 → j%2048≠25 → Transfer j)
    (i : Nat) (phase : i%2048=25) : Transfer i :=
  fromCut (fun j h => src j h.1 h.2.1 h.2.2) i phase

private theorem live25 {i : Nat} (phase : i%2048=25)
    (safe : P53Three.Safe i) : U i := by
  apply P53Three.uOfSafe safe
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

theorem fresh25 : P53Weighted.Need 25 ∧
    ¬(CollatzResidualBase0Rank0P53Phase13.Prior 25 ∨ 25%2048=13) ∧
    25%2048=25 := by
  have hu : U 25 := live25 (by decide) (by unfold P53Three.Safe; decide)
  refine ⟨hu.1,?_,by decide⟩
  intro h
  exact h.elim (fun h => h.elim
    (PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide))
    (by unfold Added P53E199.Family; decide)) (by decide)

end P53Phase25
