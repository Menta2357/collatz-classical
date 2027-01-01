import Books13
import Rank13

namespace Phase13
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53SevenE199 (Prior Added)
open P53Three (U)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- All five previous sectors plus the two intermediate classes of P28 and phase 13
    stay out of the sources of this proof. -/
def Allowed (j : Nat) : Prop := P28N19.Allowed j ∧ j%2048≠13
def IH (a : Nat) : Prop :=
  ∀ j, Allowed j → 4096 * rank j < 729 * rank a → Transfer j
def Cut : Prop := ∀ j, Allowed j → Transfer j

/-- The version at the new exterior asks only for individual surviving indices. -/
def Exterior : Prop :=
  ∀ j, P53Weighted.Need j → ¬(Prior j ∨ Added j) → j%2048≠13 → Transfer j

theorem restrict (ext : Exterior) : Cut := by
  rintro j ⟨⟨hu,⟨n3,n341,n1075,n199,n7⟩,_,_⟩,n13⟩
  apply ext _ hu.1 _ n13
  exact fun h => h.elim (PhaseSeven.avoidsParent hu n3 n341 n1075)
    (fun h' => h'.elim n7 n199)

theorem pay {a j : Nat} (ih : IH a) (flex : P53Flex.FlexSafe j)
    (off : PhaseSeven.Off j) (n941 : j%2048≠941) (n283 : j%2048≠283)
    (n13 : j%2048≠13) (e : AutoRank.Edge rows j a) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih j ⟨⟨P53Flex.uOfFlex flex ng direct fav,off,n941,n283⟩,n13⟩ (contraction e)

theorem source (t : Nat) (ih : IH (13+2048*t)) (b d : Nat)
    (ok : P53N17.Allowed b d)
    (n1075 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (n199 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (n7 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (n941 : b%Nat.gcd d 2048 ≠ 941%Nat.gcd d 2048)
    (n283 : b%Nat.gcd d 2048 ≠ 283%Nat.gcd d 2048)
    (n13 : b%Nat.gcd d 2048 ≠ 13%Nat.gcd d 2048)
    (mem : (⟨13,2048,b,d⟩ : Four.Row) ∈ uniformRows) :
    Transfer (b+d*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  exact pay ih (P53Flex.affineFlex b d t safe)
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
    (P53Three.affineAvoid n941) (P53Three.affineAvoid n283)
    (P53Three.affineAvoid n13) (uniformEdge mem t)

/-- Four forward transfers, five physical meetings. Every call uses the original IH. -/
theorem oneChain (t : Nat) (ih : IH (13+2048*t)) : Transfer (13+2048*t) := by
  intro hx
  have x1 := (P53Three.meeting (p00 t) (p01 t)).mp hx
  have y1 := source t ih 1345 196608 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=0) rfl) x1
  have x2 := (P53Three.meeting (p02 t) (p03 t)).mp y1
  have y2 := source t ih 24223 3538944 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=1) rfl) x2
  have x3 := (P53Three.meeting (p04 t) (p05 t)).mp y2
  have y3 := source t ih 2269 331776 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=2) rfl) x3
  have x4 := (P53Three.meeting (p06 t) (p07 t)).mp y3
  have y4 := source t ih 93 13824 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (List.mem_of_getElem? (i:=3) rfl) x4
  exact (P53Three.meeting (p08 t) (p09 t)).mp y4

theorem localTransfer (i : Nat) (phase : i%2048=13) (ih : IH i) : Transfer i := by
  have form : i=13+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact oneChain _ ih

theorem fromCut (ext : Cut) (i : Nat) (phase : i%2048=13) : Transfer i :=
  localTransfer i phase (fun j ok _ => ext j ok)

theorem transferFamily (ext : Exterior) (i : Nat) (phase : i%2048=13) : Transfer i :=
  fromCut (restrict ext) i phase

theorem ofStrictIH (i : Nat) (phase : i%2048=13)
    (ih : ∀ j, Allowed j → rank j < rank i → Transfer j) : Transfer i :=
  localTransfer i phase (fun j ok down => ih j ok (by omega))

theorem live {i : Nat} (phase : i%2048=13 ∨ i%2048=21) (hs : P53Three.Safe i) : U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

theorem fresh (t : Nat) :
    P53Weighted.Need (13+6144*t) ∧ ¬(Prior (13+6144*t) ∨ Added (13+6144*t)) ∧
    (13+6144*t)%2048=13 := by
  have hs := P53Three.affineSafe 13 6144 t (by unfold P53Three.AffineSafe; decide)
  have hu := live (Or.inl (by omega)) hs
  refine ⟨hu.1,?_,by omega⟩
  intro h
  exact h.elim (PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega))
    (by unfold Added P53E199.Family; omega)

theorem pending21 :
    P53Weighted.Need 21 ∧ ¬(Prior 21 ∨ Added 21) ∧ 21%2048≠13 := by
  have hu := live (i:=21) (Or.inr (by decide)) (by unfold P53Three.Safe; decide)
  refine ⟨hu.1,?_,by decide⟩
  intro h
  exact h.elim (PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide))
    (by unfold Added P53E199.Family; decide)

end Phase13
