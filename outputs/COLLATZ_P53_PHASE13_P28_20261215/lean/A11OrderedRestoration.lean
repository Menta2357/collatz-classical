import CollatzResidualBase0Rank0A111431

namespace A11OrderedRestoration

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)
open CollatzResidualBase0Rank0A111431 (Outside Hit)
open A1563Bridge (Safe)

def Row1917 (i : Nat) : Prop := i%2048=1917
def Row1387 (i : Nat) : Prop := i%2048=1387
def Rows (i : Nat) : Prop := Row1917 i ∨ Row1387 i
def JointHit (i : Nat) : Prop := Hit i ∨ Rows i

def Admitted (i : Nat) : Prop :=
  PriorAdmitted i ∧ ¬Removed i ∧ i%2048≠443 ∧ i%256≠205 ∧
    i%512≠343 ∧ ¬A1563R38.Hit i

/-- Only indices admitted by R38 must be paid. -/
def Pays (P : Prop) (row : Nat → Prop) : Prop :=
  P → ∀ i, Admitted i → row i → Transfer i

/-- Restrict an available exterior; it can only lose obligations. -/
theorem restrictOutside {a b : Nat → Prop} (subset : ∀ i, a i → b i) :
    Outside a → Outside b := by
  intro old i ha hf n443 n205 n343 n38 notB
  exact old i ha hf n443 n205 n343 n38 (fun x => notB (subset i x))

/-- Restore one excluded piece while leaving all of the other excluded pieces in place. -/
theorem addBack {piece rest : Nat → Prop}
    (pay : Pays (Outside (fun i => piece i ∨ rest i)) piece) :
    Outside (fun i => piece i ∨ rest i) → Outside rest := by
  intro h i ha hf n443 n205 n343 n38 notRest
  by_cases inPiece : piece i
  · exact pay h i ⟨ha,hf,n443,n205,n343,n38⟩ inPiece
  · exact h i ha hf n443 n205 n343 n38 (fun hi => hi.elim inPiece notRest)

theorem safe_disjoint_joint (i : Nat) (si : Safe i) : ¬JointHit i := by
  intro hi
  rcases hi with h1431 | hRows
  · exact CollatzResidualBase0Rank0A111431.safe_disjoint i si h1431
  · unfold Rows Row1917 Row1387 at hRows
    unfold Safe at si
    omega

/-- 1431 is restored first using only the safe sources of the joint exterior. -/
theorem restore1431 : Outside JointHit → Outside Rows := by
  apply addBack (piece := Hit) (rest := Rows)
  intro h i _ hi
  exact CollatzResidualBase0Rank0A111431.paid
    (CollatzResidualBase0Rank0A111431.sourcesFor h safe_disjoint_joint) i hi

/-- The order enforced by the types is 1431, then 1917, then 1387.
    In particular, the 1917 hypothesis never receives the transfer of 1387. -/
theorem restoreOrdered
    (pay1917 : Pays (Outside Rows) Row1917)
    (pay1387 : Pays (Outside Row1387) Row1387)
    (joint : Outside JointHit) :
    CollatzResidualBase0Rank0A111431.Remaining0 := by
  have forBoth := restore1431 joint
  have for1387 : Outside Row1387 :=
    addBack (piece := Row1917) (rest := Row1387) pay1917 forBoth
  intro i ha hf n443 n205 n343 n38 _
  by_cases hi : Row1387 i
  · exact pay1387 for1387 i ⟨ha,hf,n443,n205,n343,n38⟩ hi
  · exact for1387 i ha hf n443 n205 n343 n38 hi

/-- Conditional only on the two explicit row-specific transfer interfaces. -/
theorem remaining_iff_ordered
    (pay1917 : Pays (Outside Rows) Row1917)
    (pay1387 : Pays (Outside Row1387) Row1387) :
    CollatzResidualBase0Rank0A111431.Remaining0 ↔ Outside JointHit :=
  ⟨restrictOutside (fun _ h => Or.inl h), restoreOrdered pay1917 pay1387⟩

theorem pending2845 :
    Admitted 2845 ∧ ¬JointHit 2845 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := CollatzResidualBase0Rank0A111431.pending2845
  refine ⟨⟨a,b,c,d,e,f⟩,?_⟩
  intro h
  rcases h with hit | hRows
  · exact g hit
  · exact (by unfold Rows Row1917 Row1387; decide : ¬Rows 2845) hRows

end A11OrderedRestoration
