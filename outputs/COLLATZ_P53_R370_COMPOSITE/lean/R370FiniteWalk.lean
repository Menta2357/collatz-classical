import R370GreenExit

/-! The finite absorbing walk. Sums count complete words, even after absorption.
    The time window for both visits and first hitting the upper endpoint is [0,n). -/
namespace R370FiniteWalk
open R370GreenExit (G H green_recurrence exit_harmonic)

abbrev Word := List Bool

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

theorem word_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

private theorem prefix_count (b c : Bool) (x : Word) (xs : List Word) :
    (xs.map (List.cons b)).count (c::x) = if b=c then xs.count x else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih => cases b <;> cases c <;> simp [List.count_cons, ih]

theorem multiplicity (n : Nat) (w : Word) :
    (words n).count w = if w.length=n then 1 else 0 := by
  induction n generalizing w with
  | zero => cases w <;> simp [words, List.count_cons]
  | succ n ih =>
    cases w with
    | nil => simp [words, List.count_append, List.count_eq_zero]
    | cons b w => cases b <;> simp [words, List.count_append, prefix_count, ih]

def step (M a : Nat) (b : Bool) : Nat :=
  if a=0 ∨ a=M then a else if b then a+1 else a-1

theorem step_le (M a : Nat) (b : Bool) (ha : a≤M) : step M a b ≤ M := by
  unfold step
  split <;> first | omega | split <;> omega

def finish (M : Nat) : Nat → Word → Nat
  | a, [] => a
  | a, b::w => finish M (step M a b) w

def history (M : Nat) : Nat → Word → List Nat
  | _, [] => []
  | a, b::w => a :: history M (step M a b) w

-- The pre-step list records time zero, omits time n and is empty at n=0.
theorem history_time (M a : Nat) (w : Word) (t : Nat) :
    (history M a w)[t]? =
      if t<w.length then some (finish M a (w.take t)) else none := by
  induction w generalizing a t with
  | nil => simp [history]
  | cons b w ih =>
    cases t with
    | zero => simp [history, finish]
    | succ t => simp [history, ih, finish]

theorem absorbed (M a : Nat) (w : Word) (stop : a=0 ∨ a=M) : finish M a w = a := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [finish, step, stop, ih]

private theorem hit_upper (M a : Nat) (w : Word) (hit : M ∈ history M a w) :
    finish M a w = M := by
  induction w generalizing a with
  | nil => simp [history] at hit
  | cons b w ih =>
    rw [history, List.mem_cons] at hit
    rcases hit with h | h
    · exact (absorbed M a (b::w) (Or.inr h.symm)).trans h.symm
    · exact ih _ h

def total (n : Nat) (f : Word → Nat) : Nat := ((words n).map f).sum

def V (M i n a : Nat) : Nat := total n (fun w => (history M a w).count i)

-- One indicator per word. Starting at M counts if and only if n > 0.
def E (M n a : Nat) : Nat := total n (fun w => if M ∈ history M a w then 1 else 0)

private theorem sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem total_succ (n : Nat) (f : Word → Nat) :
    total (n+1) f = total n (fun w => f (false::w)) + total n (fun w => f (true::w)) := by
  unfold total
  rw [words, List.map_append, sum_append, List.map_map, List.map_map]
  rfl

private theorem total_shift (n : Nat) (f : Word → Nat) (c : Nat) :
    total n (fun w => f w + c) = total n f + 2^n*c := by
  induction n generalizing f with
  | zero => simp [total, words]
  | succ n ih =>
    rw [total_succ, total_succ n f, ih, ih, Nat.pow_succ', Nat.mul_assoc]
    omega

private theorem total_linear (n d : Nat) (f g : Word → Nat) :
    total n (fun w => d*f w + g w) = d*total n f + total n g := by
  induction n generalizing f g with
  | zero => simp [total, words]
  | succ n ih =>
    rw [total_succ, total_succ n f, total_succ n g, ih, ih, Nat.mul_add]
    omega

-- Induction on the number of bits for a terminal value plus a running cost.
-- Both branches always contribute, even when their next states are equal.
private theorem balance (M : Nat) (F : Nat → Word → Nat) (g c : Nat → Nat)
    (init : ∀ a, F a [] = g a)
    (advance : ∀ a b w, F a (b::w) = F (step M a b) w + c a)
    (localEq : ∀ a, a≤M → g a * 2 =
      (g (step M a false)+c a) + (g (step M a true)+c a))
    (n a : Nat) (ha : a≤M) : total n (F a) = 2^n*g a := by
  induction n generalizing a with
  | zero => simp [total, words, init]
  | succ n ih =>
    have branch (b : Bool) : total n (fun w => F a (b::w)) =
        2^n*(g (step M a b)+c a) := by
      simp only [advance]
      rw [total_shift, ih _ (step_le M a b ha), Nat.mul_add]
    rw [total_succ, branch false, branch true, ← Nat.mul_add, ← localEq a ha,
        Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (g a)]

theorem visits_exact (M i n a : Nat) (hi : 0<i) (hiM : i<M) (ha : a≤M) :
    M*V M i n a + total n (fun w => G M i (finish M a w)) = 2^n*G M i a := by
  unfold V
  rw [← total_linear]
  refine balance M (fun j w => M*(history M j w).count i + G M i (finish M j w))
    (G M i) (fun j => M*(if j=i then 1 else 0)) ?_ ?_ ?_ n a ha
  · intro j
    simp [history, finish]
  · intro j b w
    simp only [history, finish, List.count_cons, beq_iff_eq, Nat.mul_add]
    omega
  · intro j hj
    by_cases stop : j=0 ∨ j=M
    · have off : j≠i := by omega
      simp [step, stop, off, Nat.mul_two]
    · have h := green_recurrence M i j hi hiM (by omega) (by omega)
      rw [Nat.mul_assoc 2 M] at h
      simp only [step, if_neg stop, Bool.false_eq_true, if_false, if_true]
      omega

theorem visits_bound (M i n a : Nat) (hi : 0<i) (hiM : i<M) (ha : a≤M) :
    M*V M i n a ≤ 2^n*G M i a := by
  rw [← visits_exact M i n a hi hiM ha]
  exact Nat.le_add_right _ _

theorem height_exact (M n a : Nat) (ha : a≤M) :
    total n (finish M a) = 2^n*a := by
  refine balance M (finish M) H (fun _ => 0) ?_ ?_ ?_ n a ha
  · intro j; rfl
  · intro j b w; rfl
  · intro j hj
    by_cases stop : j=0 ∨ j=M
    · simp [step, stop, Nat.mul_two]
    · have h := exit_harmonic M j (by omega) (by omega)
      simp only [step, if_neg stop, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
      rw [Nat.mul_comm, h]

-- Words first reaching M exactly at time n retain their final height
-- in the second term. They do not contribute to the strict count E.
theorem exits_exact (M n a : Nat) (ha : a≤M) :
    M*E M n a +
      total n (fun w => if M ∈ history M a w then 0 else finish M a w) = 2^n*a := by
  unfold E
  rw [← total_linear, ← height_exact M n a ha]
  apply congrArg (total n)
  funext w
  by_cases hit : M ∈ history M a w
  · simp [hit, hit_upper M a w hit]
  · simp [hit]

theorem exits_bound (M n a : Nat) (ha : a≤M) :
    M*E M n a ≤ 2^n*a := by
  rw [← exits_exact M n a ha]
  exact Nat.le_add_right _ _

end R370FiniteWalk
