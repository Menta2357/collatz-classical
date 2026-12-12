import A2MixedPairRecharge

namespace CollatzCharacterBridge.A2NormalizedPair

open A2Header (Physical)
open StagedCylinder (Segment)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def normalize (x : Nat) : Nat := (x+5)/2
def next (m : Nat) : Nat := (9*m+7)/8

/-- The intermediate and final cofactors are positive odd integers, so the
two displayed powers are exact physical valuations. Source conditions are
stated explicitly in the theorems using this predicate. -/
def PairA (x y : Nat) : Prop :=
  ∃ z : Nat, 0<z ∧ z%2=1 ∧ 0<y ∧ y%2=1 ∧
    3*x+1=2*z ∧ 3*z+1=4*y

def PairB (x y : Nat) : Prop :=
  ∃ z : Nat, 0<z ∧ z%2=1 ∧ 0<y ∧ y%2=1 ∧
    3*x+1=4*z ∧ 3*z+1=2*y

theorem normalize_relation {x : Nat} (hodd : x%2=1) :
    2*normalize x=x+5 := by
  dsimp [normalize]
  omega

theorem normalized_domain {x : Nat} (hx : 0<x) (hodd : x%2=1) :
    3≤normalize x := by
  have rel := normalize_relation hodd
  omega

/-- Physical A=(1,2) occurs exactly in residue zero, not merely as an
affine divisibility condition. -/
theorem a_iff {x : Nat} (hx : 0<x) (hodd : x%2=1) :
    (∃ y : Nat, PairA x y) ↔ normalize x%8=0 := by
  have rel := normalize_relation hodd
  constructor
  · rintro ⟨y,z,hz,hzo,hy,hyo,h1,h2⟩
    omega
  · intro phase
    let z := (3*x+1)/2
    let y := (3*z+1)/4
    have hz : 0<z := by dsimp [z]; omega
    have hzo : z%2=1 := by dsimp [z]; omega
    have h1 : 3*x+1=2*z := by dsimp [z]; omega
    have hy : 0<y := by dsimp [y]; omega
    have hyo : y%2=1 := by dsimp [y]; omega
    have h2 : 3*z+1=4*y := by dsimp [y]; omega
    exact ⟨y,z,hz,hzo,hy,hyo,h1,h2⟩

/-- Physical B=(2,1) occurs exactly in residue seven. -/
theorem b_iff {x : Nat} (hx : 0<x) (hodd : x%2=1) :
    (∃ y : Nat, PairB x y) ↔ normalize x%8=7 := by
  have rel := normalize_relation hodd
  constructor
  · rintro ⟨y,z,hz,hzo,hy,hyo,h1,h2⟩
    omega
  · intro phase
    let z := (3*x+1)/4
    let y := (3*z+1)/2
    have hz : 0<z := by dsimp [z]; omega
    have hzo : z%2=1 := by dsimp [z]; omega
    have h1 : 3*x+1=4*z := by dsimp [z]; omega
    have hy : 0<y := by dsimp [y]; omega
    have hyo : y%2=1 := by dsimp [y]; omega
    have h2 : 3*z+1=2*y := by dsimp [y]; omega
    exact ⟨y,z,hz,hzo,hy,hyo,h1,h2⟩

theorem a_certificate {x y : Nat} (hx : 0<x) (hodd : x%2=1)
    (pair : PairA x y) :
    Segment x y 2 3 5 ∧ normalize y=next (normalize x) := by
  obtain ⟨z,hz,hzo,hy,hyo,h1,h2⟩ := pair
  have e1 : Physical x 1 1 z := Physical.edge hx hodd hz hzo (by decide) h1
  have e2 : Physical z 1 2 y := Physical.edge hz hzo hy hyo (by decide) h2
  have seg : Segment x y 2 3 5 := by
    refine ⟨by simpa only [Nat.reduceAdd] using Physical.append e1 e2,?_⟩
    change 8*y=9*x+5
    omega
  have rx := normalize_relation hodd
  have ry := normalize_relation hyo
  refine ⟨seg,?_⟩
  dsimp [next]
  omega

theorem b_certificate {x y : Nat} (hx : 0<x) (hodd : x%2=1)
    (pair : PairB x y) :
    Segment x y 2 3 7 ∧ normalize y=next (normalize x) := by
  obtain ⟨z,hz,hzo,hy,hyo,h1,h2⟩ := pair
  have book : 9*x+7=8*y := by omega
  have seg := A2MixedPairRecharge.pair_physical hx hodd hy hyo book
  have rx := normalize_relation hodd
  have ry := normalize_relation hyo
  refine ⟨seg,?_⟩
  dsimp [next]
  omega

/-- This equivalence identifies the exact exit condition for one mixed
pair. It does not assert that an iteration ever reaches that condition. -/
theorem mixed_iff {x : Nat} (hx : 0<x) (hodd : x%2=1) :
    (∃ y : Nat, PairA x y ∨ PairB x y) ↔
      normalize x%8=0 ∨ normalize x%8=7 := by
  constructor
  · rintro ⟨y,ha|hb⟩
    · exact Or.inl ((a_iff hx hodd).mp ⟨y,ha⟩)
    · exact Or.inr ((b_iff hx hodd).mp ⟨y,hb⟩)
  · intro phase
    cases phase with
    | inl ha =>
      obtain ⟨y,hy⟩ := (a_iff hx hodd).mpr ha
      exact ⟨y,Or.inl hy⟩
    | inr hb =>
      obtain ⟨y,hy⟩ := (b_iff hx hodd).mpr hb
      exact ⟨y,Or.inr hy⟩

theorem mixed_recurrence {x y : Nat} (hx : 0<x) (hodd : x%2=1)
    (pair : PairA x y ∨ PairB x y) :
    normalize y=next (normalize x) ∧
      (Segment x y 2 3 5 ∨ Segment x y 2 3 7) := by
  cases pair with
  | inl ha =>
    have c := a_certificate hx hodd ha
    exact ⟨c.2,Or.inl c.1⟩
  | inr hb =>
    have c := b_certificate hx hodd hb
    exact ⟨c.2,Or.inr c.1⟩

/-- Both branches retain their own additive when appended to a fixed N. -/
theorem transport_mixed {N x y j S B : Nat} (fromN : Segment N x j S B)
    (hx : 0<x) (hodd : x%2=1) (pair : PairA x y ∨ PairB x y) :
    normalize y=next (normalize x) ∧ orbit N (j+2)=y ∧
      (Segment N y (j+2) (S+3) (9*B+5*2^S) ∨
       Segment N y (j+2) (S+3) (9*B+7*2^S)) := by
  have rec := mixed_recurrence hx hodd pair
  cases rec.2 with
  | inl ha =>
    have full : Segment N y (j+2) (S+3) (9*B+5*2^S) := by
      simpa only [show (3:Nat)^2=9 by decide] using P5R3S5.transport fromN ha
    exact ⟨rec.1,A2Header.physical_endpoint full.physical,Or.inl full⟩
  | inr hb =>
    have full : Segment N y (j+2) (S+3) (9*B+7*2^S) := by
      simpa only [show (3:Nat)^2=9 by decide] using P5R3S5.transport fromN hb
    exact ⟨rec.1,A2Header.physical_endpoint full.physical,Or.inr full⟩

end CollatzCharacterBridge.A2NormalizedPair
