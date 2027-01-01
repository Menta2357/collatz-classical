import P53RealTree
import P53Phase29
import P53Replace29

namespace P53Real
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
open P53Local29 (Target Live Use Route)
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192

theorem size341 : P53Replace29.rows.length=341 := by rfl

theorem sameTen : P53Replace29.rows = P53Replace29.rows.take 331 ++ P53Local29.extra := by rfl

def skips (r : Nat) (e : Four.Row) : Bool :=
  decide (e.a%Nat.gcd e.d 2048 ≠ r%Nat.gcd e.d 2048)

theorem noRoot {rows : List Four.Row} {r : Nat} (skip : rows.all (skips r) = true)
    {i j : Nat} (p : i%2048=r) : ¬AutoRank.Edge rows j i := by
  rintro ⟨e,mem,t,_,rfl⟩
  have n := List.all_eq_true.mp skip e mem
  simp only [skips,decide_eq_true_eq] at n
  exact Four.affineAvoid n p

theorem noOld29 : P53Local29.clean.all (skips 29) = true := by decide +kernel

theorem transferEdge {i j : Nat} (p : Target i) (e : AutoRank.Edge P53Local29.rows j i) :
    AutoRank.Edge P53Replace29.rows j i := by
  obtain ⟨r,mem,t,hj,hi⟩ := e
  rcases List.mem_append.mp mem with old | new
  · exact False.elim (noRoot noOld29 p (j:=j) ⟨r,old,t,hj,hi⟩)
  · rw [sameTen]
    exact ⟨r,List.mem_append_right _ new,t,hj,hi⟩

theorem noCycle341 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge P53Replace29.rows) i i :=
  AutoRank.noCycle P53Replace29.checked i

/-- The modified graph imposes its own price, not the IH for the old weights. -/
def IH341 (i : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * P53Replace29.rank j < 729 * P53Replace29.rank i →
    Transfer j

theorem pay341 {i j : Nat} (p : Target i) (ih : IH341 i) (ok : Use i j) : Transfer j := by
  obtain ⟨edge,no29,⟨allowed,n39,n677⟩|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    have old : ¬Prior j := fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)
    exact ih j ⟨need,fun h => h.elim old (fun q => q.elim n39 n677)⟩
      no29 (AutoRank.contraction P53Replace29.checked (transferEdge p edge))
  · exact done

theorem run341 {i lim x n : Nat} (p : Target i) (ih : IH341 i)
    (route : Route i lim x n) : Converges x → Converges (Y i) := by
  induction route with
  | finish last => exact (P53Local345.move last).mp
  | step cross ok _ recur => exact fun hx => recur (pay341 p ih ok ((P53Local345.move cross).mp hx))

theorem phase29alt (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : IH341 i) : Transfer i := by
  rcases P53Local29.liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact run341 p ih (P53Local29.route2077 t)
  · exact run341 p ih (P53Local29.route4125 t)

theorem step29 (i : Nat) (li : SelectorCierre.Live i) (p : Target i)
    (ih : ∀ j, SelectorCierre.Live j → P53Replace29.rank j < P53Replace29.rank i → Transfer j) :
    Transfer i :=
  phase29alt i p li.1 (fun j lj _ down => ih j lj (by omega))

/-- After dispatching every 29 input, only the other live inputs need a leaf proof. -/
theorem reduceLeaves {Q : Type} (T : Tree Q)
    (other : ∀ i, SelectorCierre.Live i → ¬Target i → ∀ q n,
      Visit T i q n → T.stop q=true →
      (∀ j, SelectorCierre.Live j → P53Replace29.rank j < P53Replace29.rank i → Transfer j) →
      Transfer i) : Leaves T P53Replace29.rank := by
  intro i live q n visit stop ih
  by_cases p : Target i
  · exact step29 i live p ih
  · exact other i live p q n visit stop ih

theorem gap43 : P53Local29.rows.all (skips 43) = true ∧
    P53Replace29.rows.all (skips 43) = true := by decide +kernel

theorem noCall43 {i : Nat} (h : i%2048=43) (j : Nat) :
    ¬AutoRank.Edge P53Local29.rows j i ∧ ¬AutoRank.Edge P53Replace29.rows j i :=
  ⟨noRoot gap43.1 h,noRoot gap43.2 h⟩

theorem active43 {i : Nat} (p : i%2048=43) (hs : P53Three.Safe i) :
    Live i ∧ ¬Target i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at p <;> omega
  have off : PhaseSeven.Off i := by unfold PhaseSeven.Off; omega
  have ok : P53Local345.Allowed i :=
    ⟨⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
      by unfold P53Local322.Target; omega⟩,by omega,by omega⟩
  obtain ⟨need,cut,_⟩ := P53Local345.admissible ok
  have old : ¬Prior i := fun h => h.elim cut (fun q => q.elim ok.2.1 ok.2.2)
  exact ⟨⟨need,fun h => h.elim old (by unfold Added; omega)⟩,by unfold Target; omega⟩

/-- Gap in the two finite edge sets, not a claim about direct meetings or divergence. -/
theorem witness43 (t : Nat) :
    Live (43+55296*t) ∧ ¬Target (43+55296*t) ∧
    (∀ j, ¬AutoRank.Edge P53Local29.rows j (43+55296*t) ∧
          ¬AutoRank.Edge P53Replace29.rows j (43+55296*t)) := by
  have p : (43+55296*t)%2048=43 := by omega
  have h := active43 p (P53Three.affineSafe 43 55296 t (by unfold P53Three.AffineSafe; decide))
  exact ⟨h.1,h.2,noCall43 p⟩

end P53Real
