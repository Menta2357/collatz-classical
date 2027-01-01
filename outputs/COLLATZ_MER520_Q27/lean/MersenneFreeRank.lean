import MersenneFirstGate

namespace MersenneFreeRank
open TerrasClock (orbit)
open MersenneFirstGate (Source Paid)
open CollatzCharacterBridge.CoberturaInverted

/-- All future values of the specified inputs. No endpoint, parity or time cap. -/
def Future (P : Nat → Prop) (n : Nat) : Prop :=
  ∃ p k, P p ∧ orbit p k = n

/-- A companion may pay at its own clock. Each instance needs an independent
    proof of this fact. The enlarged set Source is used only for exclusions. -/
def Companion (i x : Nat) : Prop := x=2 ∨ Paid i x ∨ Paid i (orbit x 2)
def Ready (i p : Nat) : Prop :=
  Paid i p ∨ ∃ j < i,
    (p=Y j ∧ Companion i (X j)) ∨ (p=X j ∧ Companion i (Y j))

theorem ready_source {i p : Nat} (h : Ready i p) : Source i p := by
  rcases h with price | ⟨j,lt,⟨eq,_⟩ | ⟨eq,_⟩⟩
  · exact .inl price
  · exact .inr ⟨j,lt,.inr eq⟩
  · exact .inr ⟨j,lt,.inl eq⟩

theorem shift_meet {x y : Nat} (c : Converges x)
    (e : ∃ a b, orbit x a=orbit y b) : Converges y := by
  obtain ⟨a,b,eq⟩ := e
  have reached := (converges_shift x a).mpr c
  rw [eq] at reached
  exact (converges_shift y b).mp reached

theorem terminal {i n : Nat} (hit : Future (Ready i) n)
    (small : ∀ j < i, ∃ a b, orbit (X j) a=orbit (Y j) b)
    (region : ∀ x, Paid i x → Converges x) : Converges n := by
  have comp : ∀ x, Companion i x → Converges x := by
    rintro x (rfl | paid | paid)
    · exact ⟨1,by decide⟩
    · exact region _ paid
    · exact (converges_shift x 2).mp (region _ paid)
  obtain ⟨p,k,h,rfl⟩ := hit
  apply (converges_shift p k).mpr
  rcases h with paid | ⟨j,lt,⟨rfl,hx⟩ | ⟨rfl,hy⟩⟩
  · exact region _ paid
  · exact shift_meet (comp _ hx) (small j lt)
  · obtain ⟨a,b,eq⟩ := small j lt
    exact shift_meet (comp _ hy) ⟨b,a,eq.symm⟩

theorem ready_below {i p : Nat} (h : Ready i p) : p < Y i := by
  have src := ready_source h
  unfold Source Paid X Y at src
  unfold Y
  rcases src with h | ⟨j,lt,h⟩ <;> omega

private theorem cycle (t : Nat) : orbit 1 t=1 ∨ orbit 1 t=2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [TerrasClock.orbit_succ]
    rcases ih with a | a <;> rw [a] <;> decide

/-- A source reaching 1 can be swept exactly, including the point 2
    of the final cycle. This limit is derived from the supplied trajectory. -/
theorem complete_sweep {p t : Nat} (h : orbit p t=1) (k : Nat) :
    ∃ r ≤ t+1, orbit p r=orbit p k := by
  by_cases le : k ≤ t
  · exact ⟨k,by omega,rfl⟩
  have after : orbit p k=orbit 1 (k-t) := by
    rw [←h,←TerrasClock.orbit_add p t (k-t),Nat.add_sub_of_le (by omega : t ≤ k)]
  rcases cycle (k-t) with one | two
  · exact ⟨t,by omega,by rw [after,one,h]⟩
  · exact ⟨t+1,Nat.le_refl _,by rw [after,two,TerrasClock.orbit_succ,h]; rfl⟩

theorem finite_future {i : Nat}
    (small : ∀ j < i, ∃ a b, orbit (X j) a=orbit (Y j) b)
    (region : ∀ x, Paid i x → Converges x) :
    ∃ T : Nat, ∀ n, Future (Ready i) n ↔
      ∃ p < Y i, Ready i p ∧ ∃ k ≤ T, orbit p k=n := by
  have uniform : ∀ b : Nat, ∃ t : Nat, ∀ p < b, Ready i p →
      ∀ k, ∃ r ≤ t, orbit p r=orbit p k := by
    intro b
    induction b with
    | zero => exact ⟨0,fun _ lt => by omega⟩
    | succ b ih =>
      obtain ⟨t,ht⟩ := ih
      by_cases admitted : Ready i b
      · obtain ⟨u,hu⟩ := terminal (i:=i) (n:=b) ⟨b,0,admitted,rfl⟩ small region
        refine ⟨t+u+1,?_⟩
        intro p lt ok k
        by_cases last : p=b
        · subst p
          obtain ⟨r,lr,e⟩ := complete_sweep hu k
          exact ⟨r,by omega,e⟩
        · obtain ⟨r,lr,e⟩ := ht p (by omega) ok k
          exact ⟨r,by omega,e⟩
      · refine ⟨t,?_⟩
        intro p lt ok
        have ne : p ≠ b := fun e => admitted (e ▸ ok)
        exact ht p (by omega) ok
  obtain ⟨t,ht⟩ := uniform (Y i)
  refine ⟨t,?_⟩
  intro n
  constructor
  · rintro ⟨p,k,ok,rfl⟩
    exact ⟨p,ready_below ok,ok,ht p (ready_below ok) ok k⟩
  · rintro ⟨p,_,ok,k,_,e⟩
    exact ⟨p,k,ok,e⟩

/-- Empty gaps are defined by *all* comparisons with free source orbits. -/
def Same (A : Nat → Prop) (x y : Nat) : Prop := ∀ n, A n → (x<n ↔ y<n)

def Mark (A : Nat → Prop) (V : Nat) : Nat → Prop
  | 0 => True
  | t+1 => ¬ Same A (orbit V t) (orbit V (t+1))

def MonotoneInside (A : Nat → Prop) (f : Nat → Nat) : Prop :=
  ∀ x y, Same A x y → x ≤ y → f x ≤ f y

/-- A first hit at d needs descent on entries strictly before d. Within a gap
    neither the duration nor the intermediate physical heights are bounded. -/
def Ranked (A : Nat → Prop) (V d : Nat) : Prop :=
  ∃ f, MonotoneInside A f ∧ ∀ s t, s<t → t<d → Mark A V s → Mark A V t →
    f (orbit V t) < f (orbit V s)

def Clash (A : Nat → Prop) (V s t : Nat) : Prop :=
  s<t ∧ Mark A V s ∧ Mark A V t ∧ Same A (orbit V s) (orbit V t) ∧ orbit V s ≤ orbit V t

theorem veto {A : Nat → Prop} {V s t d : Nat} (bad : Clash A V s t) (lt : t<d) :
    ¬Ranked A V d := by
  rintro ⟨f,mono,drop⟩
  obtain ⟨st,ms,mt,eq,le⟩ := bad
  exact Nat.not_lt_of_ge (mono _ _ eq le) (drop s t st lt ms mt)

section
open Classical
variable (A : Nat → Prop) (V d : Nat)

private def qualifies (s x : Nat) : Prop :=
  Mark A V s ∧ Same A (orbit V s) x ∧ orbit V s ≤ x

/-- For a finite verified prefix the rank is the maximum of the remaining
    lengths attached to earlier or equal heights in the same gap. -/
private noncomputable def score (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if qualifies A V k x then max (d-k) (score x k) else score x k

private theorem score_upper (x k u : Nat)
    (bound : ∀ s < k, qualifies A V s x → d-s ≤ u) : score A V d x k ≤ u := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have prev := ih (fun s lt => bound s (by omega))
    rw [score]
    split
    next h =>
      have now := bound k (by omega) h
      omega
    next => exact prev

private theorem score_lower (x s k : Nat) (lt : s<k) (ok : qualifies A V s x) :
    d-s ≤ score A V d x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [score]
    by_cases last : s=k
    · subst k
      rw [if_pos ok]
      omega
    · have prev := ih (by omega)
      split <;> omega

/-- Necessary and sufficient. No descent or coverage hypothesis is used
    to construct the rank on a clash-free finite prefix. -/
theorem rank_iff :
    Ranked A V d ↔ ∀ s t, t<d → ¬Clash A V s t := by
  constructor
  · exact fun ranked _ _ lt bad => veto bad lt ranked
  · intro no
    refine ⟨fun x => score A V d x d,?_,?_⟩
    · intro x y eq xy
      apply score_upper
      rintro s lt ⟨ms,ex,le⟩
      exact score_lower A V d y s d lt ⟨ms,fun n h => (ex n h).trans (eq n h),
        Nat.le_trans le xy⟩
    · intro s t st td ms mt
      have low := score_lower A V d (orbit V s) s d (by omega)
        ⟨ms,fun _ _ => Iff.rfl,Nat.le_refl _⟩
      have high : score A V d (orbit V t) d ≤ d-t := by
        apply score_upper
        intro j _ hj
        have le : t ≤ j := Nat.le_of_not_gt (fun lt =>
          no j t td ⟨lt,hj.1,mt,hj.2.1,hj.2.2⟩)
        omega
      change score A V d (orbit V t) d < score A V d (orbit V s) d
      omega
end

theorem gap {A : Nat → Prop} {x y : Nat} (le : x ≤ y)
    (avoid : ∀ n, A n → n ≤ x ∨ y < n) : Same A x y := by
  intro n h
  have := avoid n h
  omega

theorem crossing {A : Nat → Prop} {V t n : Nat} (mem : A n)
    (sep : (orbit V t < n ∧ n ≤ orbit V (t+1)) ∨
           (orbit V (t+1) < n ∧ n ≤ orbit V t)) : Mark A V (t+1) := by
  intro same
  have := same n mem
  omega

/-- Refining the source set preserves every old entry. -/
theorem refine_mark {A B : Nat → Prop} {V t : Nat}
    (incl : ∀ n, A n → B n) (mark : Mark A V t) : Mark B V t := by
  cases t with
  | zero => trivial
  | succ t =>
    intro h
    exact mark (fun n ha => h n (incl n ha))

/-- Every refinement which repairs a clash has to cut its particular
    half-open interval. No guess about later marks is needed. -/
theorem forced_split {A B : Nat → Prop} {V s t d : Nat}
    (incl : ∀ n, A n → B n) (bad : Clash A V s t) (lt : t<d)
    (ranked : Ranked B V d) :
    ∃ n, B n ∧ orbit V s < n ∧ n ≤ orbit V t := by
  obtain ⟨st,ms,mt,_,le⟩ := bad
  apply Classical.byContradiction
  intro absent
  have eq : Same B (orbit V s) (orbit V t) := by
    apply gap le
    intro n h
    by_cases low : n ≤ orbit V s
    · exact .inl low
    · exact .inr (Nat.lt_of_not_ge (fun high => absent ⟨n,h,by omega,high⟩))
  exact veto ⟨st,refine_mark incl ms,refine_mark incl mt,eq,le⟩ lt ranked

theorem closed_future {P : Nat → Prop} {n : Nat} (h : Future P n) (k : Nat) :
    Future P (orbit n k) := by
  obtain ⟨p,j,src,rfl⟩ := h
  exact ⟨p,j+k,src,TerrasClock.orbit_add p j k⟩

end MersenneFreeRank
