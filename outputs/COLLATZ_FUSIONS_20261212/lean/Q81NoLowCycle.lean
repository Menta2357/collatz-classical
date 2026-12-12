import Front4bQ81C7Next

namespace CollatzCharacterBridge.Q81NoLowCycle

open StagedCylinder (Segment compose)
open Front4bQ81C7Next (X xAffine)
open Front4bRowC7 (seed)
open P5CompensationMeetings (Affine Word checkWord word_segment)

set_option maxHeartbeats 600000
set_option maxRecDepth 14000

/-- An odd return using only one or two divisions. -/
def LowEdge (x y : Nat) : Prop := 2*y=3*x+1 ∨ 4*y=3*x+1

def LowPath (x n : Nat) : Prop :=
  ∀ i<n, LowEdge (orbit x i) (orbit x (i+1))

theorem lowPredUnique {x z y : Nat} (left : LowEdge x y) (right : LowEdge z y) :
    x=z := by
  rcases left with h|h <;> rcases right with k|k <;> omega

theorem noLowPredOfMul3 {y : Nat} (phase : y%3=0) (x : Nat) :
    ¬ LowEdge x y := by
  intro edge
  rcases edge with edge|edge <;> omega

/-- Adjacent observations are translated in the real orbit before assembly. -/
theorem appendLow {x y m n : Nat} (pre : LowPath x m) (endPre : orbit x m=y)
    (tail : LowPath y n) : LowPath x (m+n) := by
  intro i within
  by_cases earlier : i<m
  · exact pre i earlier
  let k := i-m
  have split : m+k=i := by dsimp [k]; omega
  have live : k<n := by omega
  have edge := tail k live
  rw [←endPre,←orbit_add,←orbit_add,split,←Nat.add_assoc,split] at edge
  exact edge

/-- A low path from a point with no low predecessor has distinct cuts.
Pulling a putative repeat backwards either cancels it or produces a
predecessor of the root. -/
theorem injectiveOfRootLowPath {x n : Nat} (root : ∀ p, ¬ LowEdge p x)
    (trail : LowPath x n) :
    ∀ i≤n, ∀ j≤n, orbit x i=orbit x j → i=j := by
  intro i
  induction i with
  | zero =>
    intro _ j jn eq
    cases j with
    | zero => rfl
    | succ j =>
      have last := trail j (by omega)
      have endpoint : orbit x (j+1)=x := eq.symm
      rw [endpoint] at last
      exact False.elim (root _ last)
  | succ i ih =>
    intro ineq j jn eq
    cases j with
    | zero =>
      have last := trail i (by omega)
      have endpoint : orbit x (i+1)=x := eq
      rw [endpoint] at last
      exact False.elim (root _ last)
    | succ j =>
      have left := trail i (by omega)
      have right := trail j (by omega)
      rw [eq] at left
      exact congrArg Nat.succ (ih (by omega) j (by omega) (lowPredUnique left right))

private theorem lowAlongWord (t : Nat) {start : Affine} {word : Word}
    (checked : checkWord start word=true)
    (lows : word.all (fun e => decide (e.1=1 ∨ e.1=2))=true) :
    LowPath (start.at t) word.length := by
  induction word generalizing start with
  | nil =>
    intro i hi
    simp at hi
  | cons edge suffix ih =>
    rcases edge with ⟨a,next⟩
    change (decide (P5CompensationMeetings.EdgeCoefficients start next a) &&
      checkWord next suffix)=true at checked
    change (decide (a=1 ∨ a=2) && suffix.all (fun e => decide (e.1=1 ∨ e.1=2)))=true at lows
    have facts := Bool.and_eq_true_iff.mp checked
    have bounds := Bool.and_eq_true_iff.mp lows
    have seg := P5CompensationMeetings.affine_edge (of_decide_eq_true facts.1) t
    have endpoint := A2Header.physical_endpoint seg.physical
    have first : LowPath (start.at t) 1 := by
      intro i hi
      have i0 : i=0 := by omega
      subst i
      change LowEdge (start.at t) (orbit (start.at t) 1)
      rw [endpoint]
      rcases (of_decide_eq_true bounds.1 : a=1 ∨ a=2) with one|two
      · exact Or.inl (by simpa only [one, Nat.pow_one, Nat.mul_one] using seg.book)
      · exact Or.inr (by simpa only [two, Nat.reducePow, Nat.pow_one, Nat.mul_one] using seg.book)
    simpa only [List.length_cons,Nat.add_comm] using appendLow first endpoint (ih facts.2 bounds.2)

/-- The artificial low predecessor, used solely for backwards uniqueness. -/
private def backwardRoot : Affine :=
  ⟨618254200526646938119664102599809,926048982908189704504266658086912⟩

private def at60 : Affine :=
  ⟨463690650394985203589748076949857,694536737181142278378199993565184⟩

private def from60 : Word :=
  [(2, ⟨347767987796238902692311057712393,520902552885856708783649995173888⟩),
   (2, ⟨260825990847179177019233293284295,390676914664392531587737496380416⟩),
   (1, ⟨391238986270768765528849939926443,586015371996588797381606244570624⟩),
   (1, ⟨586858479406153148293274909889665,879023057994883196072409366855936⟩),
   (2, ⟨440143859554614861219956182417249,659267293496162397054307025141952⟩),
   (2, ⟨330107894665961145914967136812937,494450470122121797790730268856464⟩),
   (2, ⟨247580920999470859436225352609703,370837852591591348343047701642348⟩)]

private theorem from60End (t : Nat) :
    (P5CompensationMeetings.endpoint at60 from60).at t=X t := by
  rw [xAffine]
  rfl

theorem trailBeforeX (t : Nat) :
    ∃ F, Segment (seed t) F 60 94 253163701604367108480427299121 ∧
      Segment F (X t) 7 12 6229 ∧ LowPath F 7 := by
  have origin := Front4bT61S3.history60 (29+32*Front4bRowC7.parameter t)
  have anchorEq : Front4bT61S3.checkpoint60.at (29+32*Front4bRowC7.parameter t) =
      at60.at t := by
    simp only [Front4bT61S3.checkpoint60,Front4bRowC7.parameter,at60,Affine.at,
      Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
    omega
  rw [anchorEq] at origin
  have localBook : Segment (at60.at t) ((P5CompensationMeetings.endpoint at60 from60).at t)
      7 12 6229 := word_segment t at60 from60 (by decide)
  rw [from60End] at localBook
  exact ⟨at60.at t,origin,localBook,lowAlongWord t (word:=from60) (by decide) (by decide)⟩

private theorem rootStart (t : Nat) :
    (backwardRoot.at t)%3=0 ∧ LowPath (backwardRoot.at t) 8 ∧
      orbit (backwardRoot.at t) 8=X t := by
  have divisible : (backwardRoot.at t)%3=0 := by
    simp only [backwardRoot,Affine.at]
    omega
  let word : Word := (2,at60)::from60
  have cert : checkWord backwardRoot word=true := by decide
  have labels : word.all (fun e => decide (e.1=1 ∨ e.1=2))=true := by decide
  have ends := A2Header.physical_endpoint (word_segment t backwardRoot word cert).physical
  have low : LowPath (backwardRoot.at t) 8 := lowAlongWord t cert labels
  change orbit (backwardRoot.at t) 8=(P5CompensationMeetings.endpoint at60 from60).at t at ends
  rw [from60End] at ends
  exact ⟨divisible,low,ends⟩

/-- If all odd valuations so far from X are one or two, no two of its
observed cuts can coincide. The proof uses the actual seven-return
historical path, extended backwards by one hypothetical low edge. -/
theorem tailInjective (t n : Nat) (low : LowPath (X t) n) :
    ∀ i≤n, ∀ j≤n, orbit (X t) i=orbit (X t) j → i=j := by
  obtain ⟨divisible,pre,ends⟩ := rootStart t
  have whole := appendLow pre ends low
  have injective := injectiveOfRootLowPath (noLowPredOfMul3 divisible) whole
  intro i ineq j jn eq
  have lifted : orbit (backwardRoot.at t) (8+i)=orbit (backwardRoot.at t) (8+j) := by
    rw [orbit_add,orbit_add,ends]
    exact eq
  have pair := injective (8+i) (by omega) (8+j) (by omega) lifted
  omega

end CollatzCharacterBridge.Q81NoLowCycle
