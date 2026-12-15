import FourCore

namespace AutoRank
set_option maxHeartbeats 3000000

structure Sector where
  m : Nat
  r : Nat
  w : Nat

def bound (pred : Sector → Bool) : List Sector → Nat
  | [] => 1
  | s::ss => max (if pred s then s.w else 1) (bound pred ss)

theorem baseBound (f : Sector → Bool) (ss : List Sector) : 1 ≤ bound f ss := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih => simp only [bound]; omega

theorem mono (ss : List Sector) (f g : Sector → Bool)
    (imp : ∀ s, f s = true → g s = true) : bound f ss ≤ bound g ss := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    simp only [bound]
    have h := imp s
    by_cases h1 : f s = true
    · rw [if_pos h1, if_pos (h h1)]
      omega
    · rw [if_neg h1]
      by_cases h2 : g s = true
      · rw [if_pos h2]
        have base := baseBound f ss
        omega
      · rw [if_neg h2]
        omega

def wt (ss : List Sector) (x : Nat) :=
  bound (fun g => decide (x%g.m = g.r)) ss

def low (ss : List Sector) (x d : Nat) :=
  bound (fun g => decide (x%g.m=g.r ∧ d%g.m=0)) ss

def high (ss : List Sector) (x d : Nat) :=
  bound (fun g => decide (x%Nat.gcd d g.m=g.r%Nat.gcd d g.m)) ss

theorem lower (ss : List Sector) (x d t : Nat) :
    low ss x d ≤ wt ss (x+d*t) := by
  apply mono
  intro g h
  simp only [decide_eq_true_eq] at h ⊢
  have hz : (d*t)%g.m=0 := by rw [Nat.mul_mod,h.2,Nat.zero_mul,Nat.zero_mod]
  rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod,h.1]

theorem upper (ss : List Sector) (x d t : Nat) :
    wt ss (x+d*t) ≤ high ss x d := by
  apply mono
  intro g h
  simp only [decide_eq_true_eq] at h ⊢
  exact Decidable.byContradiction (fun n => Four.affineAvoid n h)

def rank (ss : List Sector) (x : Nat) := wt ss x * (2*x+1)

def check (ss : List Sector) (e : Four.Row) : Bool :=
  let v := high ss e.b e.s
  let w := low ss e.a e.d
  decide (4096*(v*(2*e.b+1)) < 729*(w*(2*e.a+1))) &&
  decide (4096*(v*(2*e.s)) ≤ 729*(w*(2*e.d)))

theorem expand (w a d t : Nat) :
    w*(2*(a+d*t)+1) = w*(2*a+1)+w*(2*d)*t := by
  rw [show 2*(a+d*t)+1 = (2*a+1)+2*d*t by
    rw [Nat.mul_assoc 2 d t,Nat.mul_add]; omega, Nat.mul_add, Nat.mul_assoc w (2*d) t]

theorem sound (ss : List Sector) (e : Four.Row) (valid : check ss e = true) (t : Nat) :
    4096*rank ss (e.b+e.s*t) < 729*rank ss (e.a+e.d*t) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096
    (Nat.mul_le_mul_right _ (upper ss e.b e.s t))) ?_
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729
    (Nat.mul_le_mul_right _ (lower ss e.a e.d t)))
  have hs := Nat.mul_le_mul_right t valid.2
  rw [Nat.mul_assoc 4096, Nat.mul_assoc 729] at hs
  rw [expand,expand,Nat.mul_add 4096,Nat.mul_add 729]
  exact Nat.add_lt_add_of_lt_of_le valid.1 hs

def Edge (rows : List Four.Row) (j i : Nat) : Prop :=
  ∃ e ∈ rows, ∃ t : Nat, j=e.b+e.s*t ∧ i=e.a+e.d*t

variable {ss : List Sector} {rows : List Four.Row}

theorem contraction (valid : rows.all (check ss) = true) {j i : Nat} (h : Edge rows j i) :
    4096*rank ss j < 729*rank ss i := by
  obtain ⟨e,he,t,rfl,rfl⟩ := h
  exact sound ss e (List.all_eq_true.mp valid e he) t

theorem strict (valid : rows.all (check ss) = true) {j i : Nat} (h : Edge rows j i) :
    rank ss j < rank ss i := by
  have hlt := contraction valid h
  omega

theorem wellFounded (valid : rows.all (check ss) = true) : WellFounded (Edge rows) :=
  Subrelation.wf (fun h => strict valid h) (measure (rank ss)).wf

theorem noCycle (valid : rows.all (check ss) = true) (i : Nat) :
    ¬ Relation.TransGen (Edge rows) i i := by
  have chain : ∀ {a b}, Relation.TransGen (Edge rows) a b → rank ss a < rank ss b := by
    intro a b h
    induction h with
    | single e => exact strict valid e
    | tail _ e ih => exact Nat.lt_trans ih (strict valid e)
  exact fun h => (Nat.lt_irrefl _) (chain h)
end AutoRank
