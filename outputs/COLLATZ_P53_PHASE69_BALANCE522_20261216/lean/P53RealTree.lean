import Actual

namespace P53Real
open CollatzCharacterBridge.CoberturaInverted
open SelectorCierre (Live CompleteSelector)
set_option maxHeartbeats 4000000

/-- A binary decision tree, possibly infinite or shared. The next bit is the
    low bit of the still unread quotient of a SINGLE natural input. -/
structure Tree (Q : Type) where
  start : Q
  next : Q → Bool → Q
  stop : Q → Bool

variable {Q : Type} (T : Tree Q)

def child (q : Q) (n : Nat) := T.next q (decide (n%2=1))

inductive Visit (i : Nat) : Q → Nat → Prop where
  | start : Visit i T.start i
  | step {q n} : Visit i q n → T.stop q = false → Visit i (child T q n) (n/2)

inductive Served : Q → Nat → Prop where
  | done {q n} : T.stop q = true → Served q n
  | next {q n} : T.stop q = false → Served (child T q n) (n/2) → Served q n

def Covers : Prop := ∀ i, Live i → Served T T.start i

/-- A bad branch needs a single live witness for its prefix. Its suffix
    consists entirely of zero bits. B is an invariant disjoint from leaves. -/
def BadTail : Prop :=
  ∃ (i : Nat) (q : Q) (B : Q → Prop), Live i ∧ Visit T i q 0 ∧ B q ∧
    ∀ x, B x → T.stop x = false ∧ B (T.next x false)

theorem propagate {i n : Nat} {q : Q} (v : Visit T i q n)
    (s : Served T T.start i) : Served T q n := by
  induction v with
  | start => exact s
  | step _ no ih =>
    cases ih with
    | done yes => simp [no] at yes
    | next _ rest => exact rest

theorem drain {i : Nat}
    (zero : ∀ q, Visit T i q 0 → Served T q 0) :
    ∀ (n : Nat) (q : Q), Visit T i q n → Served T q n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q v
    by_cases h : n=0
    · subst n
      exact zero q v
    cases e : T.stop q with
    | true => exact .done e
    | false => exact .next e (ih (n/2) (by omega) _ (.step v e))

theorem zeroCriterion : Covers T ↔ ∀ i, Live i → ∀ q, Visit T i q 0 → Served T q 0 := by
  constructor
  · exact fun c i hi _ v => propagate T v (c i hi)
  · exact fun h i hi => drain T (h i hi) i T.start .start

theorem noTrapOnServed {B : Q → Prop}
    (inv : ∀ x, B x → T.stop x=false ∧ B (T.next x false))
    {q : Q} {n : Nat} (s : Served T q n) : n=0 → B q → False := by
  induction s with
  | done yes =>
    intro _ b
    have e := (inv _ b).1
    simp [e] at yes
  | next _ _ ih =>
    intro h b
    subst h
    exact ih rfl (inv _ b).2

theorem concreteBranch : Covers T ↔ ¬ BadTail T := by
  rw [zeroCriterion]
  constructor
  · rintro ok ⟨i,q,B,hi,v,b,inv⟩
    exact noTrapOnServed T inv (ok i hi q v) rfl b
  · intro no i hi q v
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨i,q,fun x => ¬Served T x 0,hi,v,miss,?_⟩
    intro x h
    cases e : T.stop x with
    | true => exact False.elim (h (.done e))
    | false => exact ⟨rfl,fun s => h (.next e s)⟩

/-- A local certificate need only decrease on reachable zero-tail edges.
    While any positive quotient remains, division by two supplies progress. -/
theorem byFuel (fuel : Q → Nat)
    (drop : ∀ i, Live i → ∀ q, Visit T i q 0 → T.stop q=false →
      fuel (T.next q false) < fuel q) : Covers T := by
  rw [zeroCriterion]
  intro i hi
  suffices h : ∀ k, ∀ q, fuel q=k → Visit T i q 0 → Served T q 0 from
    fun q v => h _ q rfl v
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q eq v
    cases e : T.stop q with
    | true => exact .done e
    | false =>
      have lt := drop i hi q v e
      rw [eq] at lt
      exact .next e (ih _ lt _ rfl (.step v e))

def Leaves (rank : Nat → Nat) : Prop :=
  ∀ i, Live i → ∀ q n, Visit T i q n → T.stop q=true →
    (∀ j, Live j → rank j < rank i → Transfer j) → Transfer i

theorem reachLeaf {i n : Nat} {q : Q} (s : Served T q n) (v : Visit T i q n) :
    ∃ x m, Visit T i x m ∧ T.stop x=true := by
  induction s with
  | done yes => exact ⟨_,_,v,yes⟩
  | next no _ ih => exact ih (.step v no)

theorem selector (rank : Nat → Nat) (leaves : Leaves T rank)
    (no : ¬BadTail T) : CompleteSelector rank := by
  intro i hi
  obtain ⟨x,n,v,stop⟩ := reachLeaf T ((concreteBranch T).mpr no i hi) .start
  exact leaves i hi x n v stop

/-- Conditional only. Existence of a tree with both proofs remains open. -/
theorem sufficient (rank : Nat → Nat) (leaves : Leaves T rank) (no : ¬BadTail T) :
    ∀ n : Nat, 0<n → Converges n :=
  (SelectorCierre.collatz_iff_selector rank).mpr (selector T rank leaves no)

end P53Real
