import LocalCalls289
import CollatzResidualBase0Rank0P53Phase13

namespace CollatzResidualBase0Rank0P53Phase21_25
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase13.Prior i ∨ i%2048=13
def Added (i : Nat) : Prop := i%2048=21 ∨ i%2048=25
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Added i)

theorem exterior (rem : Remaining0) : Phase21.Exterior := by
  rintro i ⟨⟨hu,⟨n3,n341,n1075,n199,n7⟩,_,_⟩,n13⟩ n21 n25
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := hu.1
  exact rem i p nf n443 n205 n343 n38 (by
    rintro (((old | (seven | e199)) | phase13) | (phase21 | phase25))
    · exact PhaseSeven.avoidsParent hu n3 n341 n1075 old
    · exact n7 seven
    · exact n199 e199
    · exact n13 phase13
    · exact n21 phase21
    · exact n25 phase25)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase13.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases phase : Added i
  · exact SelectorAudit289.fromPointwise (exterior rem) i phase
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old phase)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase13.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase13.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Added i)) ↔
      P53Weighted.Need i ∧ ¬Prior i ∧ Added i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh21 : P53Weighted.Need 21 ∧ ¬Prior 21 ∧ Added 21 :=
  ⟨Phase21.fresh21.1, Phase21.fresh21.2.1, Or.inl Phase21.fresh21.2.2.1⟩

theorem fresh25 : P53Weighted.Need 25 ∧ ¬Prior 25 ∧ Added 25 :=
  ⟨P53Phase25.fresh25.1,P53Phase25.fresh25.2.1,Or.inr P53Phase25.fresh25.2.2⟩

theorem pending1 : P53Weighted.Need 1 ∧ ¬(Prior 1 ∨ Added 1) := by
  have hu : P53Three.U 1 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 1 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 1 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨hu.1,?_⟩
  rintro (((old | (seven | e199)) | h13) | (h21 | h25))
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
end CollatzResidualBase0Rank0P53Phase21_25
