import R370FirstSign

/-! The stopped tree of physical parity bits. A bit is consumed at every step,
including a hold and every step after absorption. Only departures changing height
at an interior level i earn a Green charge. The signed offset evolves at holds. -/
namespace R370JumpGreen
open R370Multi (State child)
open R370FirstSign (advance target height_bit)
open R370GreenExit (G H green_recurrence exit_harmonic)
open R370FiniteWalk (Word words total)

def step (M : Nat) (s : State) (b : Bool) : State :=
  if 0<s.d ∧ s.d<M then advance s b else s

theorem interior_step (M : Nat) (s : State) (b : Bool) (lo : 0<s.d) (hi : s.d<M) :
    step M s b = child s b.toNat := by
  rw [step, if_pos ⟨lo,hi⟩]; rfl

theorem heights (M : Nat) (s : State) (lo : 0<s.d) (hi : s.d<M) :
    ((step M s false).d, (step M s true).d) =
      if s.B%2=0 then (s.d,s.d) else (s.d+1,s.d-1) := by
  simp only [step, if_pos (And.intro lo hi), height_bit _ _ lo]
  split <;> rfl

theorem step_le (M : Nat) (s : State) (b : Bool) (bound : s.d≤M) :
    (step M s b).d≤M := by
  unfold step
  split
  next h =>
    rw [height_bit _ _ h.1]
    unfold target
    split <;> first | omega | split <;> omega
  next => exact bound

def mark (M i : Nat) (s : State) : Nat :=
  if 0<s.d ∧ s.d<M ∧ s.d=i ∧ s.B%2=1 then 1 else 0

theorem mark_iff (M i : Nat) (s : State) (b : Bool) :
    mark M i s=1 ↔ s.d=i ∧ (step M s b).d≠s.d := by
  by_cases h : 0<s.d ∧ s.d<M
  · rw [step, if_pos h, ne_eq, R370FirstSign.same_iff _ _ h.1]
    unfold mark
    split <;> omega
  · rw [step, if_neg h]
    unfold mark
    split <;> omega

theorem green_step (M i : Nat) (s : State) (hi : 0<i) (hiM : i<M) :
    2*G M i s.d = G M i (step M s false).d + G M i (step M s true).d +
      2*M*mark M i s := by
  by_cases h : 0<s.d ∧ s.d<M
  · simp only [step, if_pos h, height_bit _ _ h.1]
    by_cases p : s.B%2=0
    · simp [p,mark,Nat.two_mul]
    · have odd : s.B%2=1 := by omega
      simp only [if_neg p, target, Bool.false_eq_true, if_false, if_true]
      have m : mark M i s=(if s.d=i then 1 else 0) := by simp [mark,h.1,h.2,odd]
      rw [m, Nat.add_comm (G M i (s.d+1)), green_recurrence M i s.d hi hiM h.1 h.2]
  · have m : mark M i s=0 := by unfold mark; split <;> omega
    simp [step,h,m,Nat.two_mul]

theorem height_step (M : Nat) (s : State) :
    2*H s.d = H (step M s false).d + H (step M s true).d := by
  by_cases h : 0<s.d ∧ s.d<M
  · simp only [step, if_pos h, height_bit _ _ h.1]
    by_cases p : s.B%2=0
    · simp [p,Nat.two_mul]
    · simp only [if_neg p, target, Bool.false_eq_true, if_false, if_true]
      rw [Nat.add_comm, exit_harmonic M s.d h.1 h.2]
  · simp [step,h,Nat.two_mul]

def finish (M : Nat) : State → Word → State
  | s, [] => s
  | s, b::w => finish M (step M s b) w

def history (M : Nat) : State → Word → List State
  | _, [] => []
  | s, b::w => s :: history M (step M s b) w

theorem history_time (M : Nat) (s : State) (w : Word) (t : Nat) :
    (history M s w)[t]? =
      if t<w.length then some (finish M s (w.take t)) else none := by
  induction w generalizing s t with
  | nil => simp [history]
  | cons b w ih =>
    cases t with
    | zero => simp [history,finish]
    | succ t => simp [history,ih,finish]

theorem absorbed (M : Nat) (s : State) (w : Word) (stop : s.d=0 ∨ s.d=M) :
    finish M s w = s := by
  have off : ¬(0<s.d ∧ s.d<M) := by omega
  induction w with
  | nil => rfl
  | cons b w ih => simp only [finish,step,if_neg off,ih]

def jumps (M i : Nat) (s : State) (w : Word) : Nat :=
  ((history M s w).map (mark M i)).sum

def J (M i n : Nat) (s : State) : Nat := total n (jumps M i s)
def terminal (M n : Nat) (s : State) (g : Nat → Nat) : Nat :=
  total n (fun w => g (finish M s w).d)

-- E uses the same strict interval [0,n) as the marks. ByEnd also counts time n.
def E (M n : Nat) (s : State) : Nat :=
  total n (fun w => if M∈(history M s w).map State.d then 1 else 0)
def byEnd (M n : Nat) (s : State) : Nat :=
  total n (fun w => if (finish M s w).d=M then 1 else 0)

private theorem add_sums (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem branches (n : Nat) (f : Word → Nat) :
    total (n+1) f = total n (fun w => f (false::w)) + total n (fun w => f (true::w)) := by
  unfold total
  rw [words,List.map_append,add_sums,List.map_map,List.map_map]
  rfl

private theorem prefix_cost (n : Nat) (c : Nat) (f : Word → Nat) :
    total n (fun w => c + f w) = 2^n*c + total n f := by
  induction n generalizing f with
  | zero => simp [total,words]
  | succ n ih =>
    rw [branches,branches n f,ih,ih,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem jumps_succ (M i n : Nat) (s : State) :
    J M i (n+1) s = 2^(n+1)*mark M i s +
      (J M i n (step M s false) + J M i n (step M s true)) := by
  unfold J
  rw [branches]
  have next (b : Bool) (w : Word) : jumps M i s (b::w)=mark M i s + jumps M i (step M s b) w := by
    simp only [jumps,history,List.map_cons,List.sum_cons]
  simp only [next]
  rw [prefix_cost,prefix_cost,Nat.pow_succ',Nat.mul_assoc]
  omega

theorem terminal_succ (M n : Nat) (s : State) (g : Nat → Nat) :
    terminal M (n+1) s g =
      terminal M n (step M s false) g + terminal M n (step M s true) g := by
  unfold terminal
  rw [branches]
  rfl

-- Both subtrees have 2^n completions. No distribution for the time to the
-- next jump is used, and the two subtrees can have different signed offsets.
theorem jumps_exact (M i n : Nat) (s : State) (hi : 0<i) (hiM : i<M) (bd : s.d≤M) :
    M*J M i n s + terminal M n s (G M i) = 2^n*G M i s.d := by
  induction n generalizing s with
  | zero => simp [J,terminal,total,words,jumps,history,finish]
  | succ n ih =>
    have left := ih (step M s false) (step_le M s false bd)
    have right := ih (step M s true) (step_le M s true bd)
    have charge : M*(2^(n+1)*mark M i s) = 2^n*(2*M*mark M i s) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [jumps_succ,terminal_succ,Nat.mul_add,Nat.mul_add M (J M i n _),charge,
        Nat.pow_succ, Nat.mul_assoc (2^n) 2, green_step M i s hi hiM,
        Nat.mul_add (2^n) (_+_), Nat.mul_add (2^n) (G M i _)]
    omega

theorem jumps_bound (M i n : Nat) (s : State) (hi : 0<i) (hiM : i<M) (bd : s.d≤M) :
    M*J M i n s ≤ 2^n*G M i s.d := by
  rw [← jumps_exact M i n s hi hiM bd]
  exact Nat.le_add_right _ _

theorem height_exact (M n : Nat) (s : State) (bd : s.d≤M) :
    total n (fun w => (finish M s w).d) = 2^n*s.d := by
  change terminal M n s H = 2^n*H s.d
  induction n generalizing s with
  | zero => simp [terminal,total,words,finish]
  | succ n ih =>
    rw [terminal_succ,ih _ (step_le M s false bd),ih _ (step_le M s true bd),
        ← Nat.mul_add,← height_step,Nat.pow_succ,Nat.mul_assoc]

private theorem upper_stays (M : Nat) (s : State) (w : Word)
    (hit : M ∈ (history M s w).map State.d) : (finish M s w).d=M := by
  induction w generalizing s with
  | nil => simp [history] at hit
  | cons b w ih =>
    rw [history,List.map_cons,List.mem_cons] at hit
    rcases hit with h | h
    · rw [absorbed M s (b::w) (.inr h.symm)]
      exact h.symm
    · exact ih _ h

private theorem scale_le (n c : Nat) (f g : Word → Nat) (h : ∀ w, c*f w ≤ g w) :
    c*total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => simpa [total,words] using h []
  | succ n ih =>
    rw [branches,branches n g,Nat.mul_add]
    exact Nat.add_le_add (ih _ _ (fun w => h (false::w))) (ih _ _ (fun w => h (true::w)))

theorem exits_le_end (M n : Nat) (s : State) : E M n s ≤ byEnd M n s := by
  unfold E byEnd
  rw [← Nat.one_mul (total n _)]
  apply scale_le
  intro w
  by_cases hit : M∈(history M s w).map State.d
  · simp [hit,upper_stays M s w hit]
  · simp [hit]

theorem by_end_bound (M n : Nat) (s : State) (bd : s.d≤M) :
    M*byEnd M n s ≤ 2^n*s.d := by
  rw [← height_exact M n s bd]
  apply scale_le
  intro w
  split <;> simp_all

theorem exits_bound (M n : Nat) (s : State) (bd : s.d≤M) :
    M*E M n s ≤ 2^n*s.d :=
  Nat.le_trans (Nat.mul_le_mul_left M (exits_le_end M n s)) (by_end_bound M n s bd)

end R370JumpGreen
