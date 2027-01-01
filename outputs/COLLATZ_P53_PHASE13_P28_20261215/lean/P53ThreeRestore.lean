import P53ThreeAWhole

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open P53Block1365 (Block)

set_option maxHeartbeats 3000000

/-- The exterior keeps every historical filter and excludes exactly A, G, D. -/
def Remaining0 : Prop := ∀ i, U i → Transfer i

theorem ihOfExterior (ext : Remaining0) (i : Nat) : IH i := by
  intro j uj _
  exact ext j uj

theorem restoreNeed (ext : Remaining0) (i : Nat)
    (need : P53Weighted.Need i) : Transfer i := by
  by_cases ha : A i
  · exact transferA i ha need (ihOfExterior ext i)
  by_cases hg : G i
  · have eq : i=g (i/2048) := by unfold G at hg; unfold g; omega
    rw [eq]
    exact transferG (i/2048) (ihOfExterior ext (g (i/2048)))
  by_cases hd : D i
  · have eq : i=d (i/1179648) := by unfold D at hd; unfold d; omega
    rw [eq]
    exact transferD (i/1179648) (ihOfExterior ext (d (i/1179648)))
  · exact ext i ⟨need,by
      unfold Removed
      rintro (a | g | d)
      · exact ha a
      · exact hg g
      · exact hd d⟩

theorem restore (ext : Remaining0) :
    CollatzResidualBase0Rank0P53Block1365.Remaining0 := by
  intro i prior nf n443 n205 n343 n38 notExtra
  have adm : Admitted i := ⟨prior,nf,n443,n205,n343,n38⟩
  have noOld : ¬(Old i ∨ Added i) := fun h => notExtra (Or.inr h)
  have noBlock : ¬Block i := fun h => notExtra (Or.inl h)
  exact restoreNeed ext i ⟨⟨adm,noOld⟩,noBlock⟩

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Block1365.Remaining0 ↔ Remaining0 := by
  constructor
  · intro prior i ⟨⟨⟨adm,noOld⟩,noBlock⟩,noNew⟩
    rcases adm with ⟨p,nf,n443,n205,n343,n38⟩
    exact prior i p nf n443 n205 n343 n38
      (fun h => h.elim noBlock noOld)
  · exact restore

theorem pending3 : P53Weighted.Stock 3 ∧ ¬Removed 3 := by
  have old := CollatzResidualBase0Rank0P53Block1365.pending3
  refine ⟨⟨old.1.1,?_⟩,?_⟩
  · intro h
    exact old.2 (Or.inr h)
  · unfold Removed A G D
    decide

end P53Three
