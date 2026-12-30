import R370StateClock

/-! Finite occupation in the physical tree stopped at 0 and M. Each arriving
state is paired with all suffixes of the remaining length. The terminal Green
value covers an unmatched entry even at the exact horizon. -/
namespace R370Occupation
open R370Multi (State)
open R370FiniteWalk (Word words total word_count)
open R370StateClock (clock clock_bound arrivals arrival_suffixes episodes
  entries durations occupation total_durations total_entries)
open R370GreenExit (G green_bound)
open R370JumpGreen (step finish terminal jumps_exact)
open R370ValuationThree (s)

private theorem sums_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

private theorem branches (n : Nat) (f : Word → Nat) :
    total (n+1) f = total n (fun w => f (false::w)) + total n (fun w => f (true::w)) := by
  unfold total
  rw [words,List.map_append,sums_append,List.map_map,List.map_map]
  rfl

private theorem total_add (n : Nat) (f g : Word → Nat) :
    total n (fun w => f w + g w) = total n f + total n g := by
  unfold total
  induction words n with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem total_one (n : Nat) : total n (fun _ => 1)=2^n := by
  change ((words n).map (Function.const Word 1)).sum=_
  rw [List.map_const,List.sum_replicate_nat,word_count,Nat.mul_one]

private theorem scale_le (n c : Nat) (f g : Word → Nat) (h : ∀ w, c*f w ≤ g w) :
    c*total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => simpa [total,words] using h []
  | succ n ih =>
    rw [branches,branches n g,Nat.mul_add]
    exact Nat.add_le_add (ih _ _ (fun w => h (false::w))) (ih _ _ (fun w => h (true::w)))

-- A bound for the sum at each entry state is enough. No pointwise estimate
-- on a single word, and no restriction on the exit sign, is needed.
theorem arrivals_bound (M i C : Nat) (f : State → Word → Nat)
    (localBound : ∀ t : State, t.d=i → ∀ k, total k (f t) ≤ C*2^k)
    (n : Nat) (q : State) :
    total n (arrivals M i f q) ≤ C*total n (arrivals M i (fun _ _ => 1) q) := by
  induction n generalizing q with
  | zero => simp [total,words,arrivals]
  | succ n ih =>
    have branch (b : Bool) :
        total n (fun w => arrivals M i f q (b::w)) ≤
        C*total n (fun w => arrivals M i (fun _ _ => 1) q (b::w)) := by
      rw [arrival_suffixes,arrival_suffixes,Nat.mul_add]
      apply Nat.add_le_add _ (ih (step M q b))
      by_cases hit : q.d≠i ∧ (step M q b).d=i
      · rw [if_pos hit,if_pos hit,total_one]
        exact localBound _ hit.2 n
      · simp only [if_neg hit,Nat.mul_zero,Nat.le_refl]
    rw [branches,branches n (arrivals M i (fun _ _ => 1) q),Nat.mul_add]
    exact Nat.add_le_add (branch false) (branch true)

theorem episodes_bound (M i C : Nat) (f : State → Word → Nat)
    (localBound : ∀ t : State, t.d=i → ∀ k, total k (f t) ≤ C*2^k)
    (n : Nat) (q : State) :
    total n (episodes M i f q) ≤ C*total n (entries M i q) := by
  have rest := arrivals_bound M i C f localBound n q
  unfold entries episodes
  by_cases start : q.d=i
  · simp only [if_pos start]
    rw [total_add,total_add n (fun _ => 1),total_one,Nat.mul_add]
    exact Nat.add_le_add (localBound q start n) rest
  · simp only [if_neg start,Nat.zero_add]
    exact rest

theorem durations_bound (M i n : Nat) (hi : 0<i) (q : State) :
    total n (durations M i q) ≤ (s i+2)*total n (entries M i q) := by
  apply episodes_bound M i (s i+2) clock _ n q
  intro t level k
  rw [← level]
  exact clock_bound t (by omega) k

-- O sums occupation at times 0,...,n-1. Last counts words ending at i.
-- A new entry at time n is recorded by entries, with clock [] = 0.
def O (M i n : Nat) (q : State) := total n (occupation M i q)
def lastAt (M i n : Nat) (q : State) :=
  total n (fun w => if (finish M q w).d=i then 1 else 0)

theorem occupation_entries (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) :
    O M i n q ≤ (s i+2)*total n (entries M i q) := by
  rw [O,← total_durations M i n hi hiM]
  exact durations_bound M i n hi q

-- Each of i and M-i is positive, so each is at most their product.
theorem green_diagonal (M i : Nat) (hi : 0<i) (hiM : i<M) : M ≤ G M i i := by
  have left := Nat.le_mul_of_pos_right i (show 0<M-i by omega)
  have right := Nat.le_mul_of_pos_left (M-i) hi
  rw [G,Nat.min_self,Nat.max_self,Nat.mul_assoc]
  omega

theorem terminal_cover (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) :
    M*lastAt M i n q ≤ terminal M n q (G M i) := by
  unfold lastAt terminal
  apply scale_le
  intro w
  by_cases atI : (finish M q w).d=i
  · rw [if_pos atI,Nat.mul_one,atI]
    exact green_diagonal M i hi hiM
  · rw [if_neg atI,Nat.mul_zero]
    exact Nat.zero_le _

-- Green's terminal term is retained until it has paid for the unmatched entry.
theorem entries_green (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) (bd : q.d≤M) :
    M*total n (entries M i q) ≤ 2^n*G M i q.d := by
  rw [total_entries,Nat.mul_add,← jumps_exact M i n q hi hiM bd]
  exact Nat.add_le_add_left (terminal_cover M i n hi hiM q) _

theorem occupation_green (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) (bd : q.d≤M) :
    M*O M i n q ≤ (s i+2)*(2^n*G M i q.d) := by
  apply Nat.le_trans (Nat.mul_le_mul_left M (occupation_entries M i n hi hiM q))
  rw [Nat.mul_left_comm M]
  exact Nat.mul_le_mul_left _ (entries_green M i n hi hiM q bd)

theorem occupation_bound (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) (bd : q.d≤M) :
    O M i n q ≤ 2^n*(2*min q.d i*(s i+2)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<M by omega)
  calc
    M*O M i n q ≤ (s i+2)*(2^n*G M i q.d) := occupation_green M i n hi hiM q bd
    _ ≤ (s i+2)*(2^n*(2*M*min q.d i)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (green_bound M i q.d))
    _ = M*(2^n*(2*min q.d i*(s i+2))) := by ac_rfl

-- Weaker versions with the explicit endpoint correction and its uniform bound.
theorem occupation_last (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) (bd : q.d≤M) :
    M*O M i n q ≤ (s i+2)*(2^n*G M i q.d+M*lastAt M i n q) := by
  apply Nat.le_trans (occupation_green M i n hi hiM q bd)
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem occupation_coarse (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) (bd : q.d≤M) :
    M*O M i n q ≤ (s i+2)*2^n*(G M i q.d+M) := by
  rw [Nat.mul_assoc]
  apply Nat.le_trans (occupation_green M i n hi hiM q bd)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end R370Occupation
