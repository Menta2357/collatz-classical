import R370FrameWait
import R370DyadicBounds
import R370JumpGreen

/-! Finite first-jump clocks, with the jump bit included. The auxiliary frame
is constructed for any signed offset. Episodes refer to the stopped physical tree. -/
namespace R370StateClock
open R370Multi (State Frame)
open R370FiniteWalk (Word words total word_count multiplicity)
open R370FirstSign (first advance)
open R370DyadicBounds (scaled scaled_bound)
open R370JumpGreen (step finish history mark jumps)

def frame (q : State) : Frame :=
  let x := (-q.B).toNat
  ⟨x, ((↑(3^q.d*x : Nat) : Int)+q.B).toNat, 1, 3^q.d, q⟩

theorem frame_valid (q : State) (hd : 0<q.d) : (frame q).valid := by
  have large := Nat.le_mul_of_pos_left (-q.B).toNat (Nat.pow_pos (by decide : 0<3) (n:=q.d))
  have pos : 0 ≤ (↑(3^q.d*(-q.B).toNat : Nat) : Int)+q.B := by omega
  refine ⟨?_,Nat.mul_one _ |>.symm,rfl,?_⟩
  · unfold R370Multi.Rel frame R370Multi.p
    dsimp only
    rw [Int.toNat_of_nonneg pos,Int.natCast_mul]
  · change q.d=0 → 0≤q.B
    omega

def waiting (q : State) (n : Nat) :=
  (words n).countP (fun w => decide (first q w=none))

theorem waiting_exact (q : State) (hd : 0<q.d) (n : Nat) :
    waiting q n = if (2:Int)^min n (R370ValuationThree.s q.d) ∣ q.B then
      2^min n (R370ValuationThree.s q.d) else 0 :=
  R370FrameWait.exact_count (frame q) (frame_valid q hd) hd n

theorem waiting_bound (q : State) (hd : 0<q.d) (n : Nat) :
    waiting q n ≤ 2^min n (R370ValuationThree.s q.d) :=
  R370FrameWait.count_bound (frame q) (frame_valid q hd) hd n

-- No bit remains at the horizon. An odd offset spends one bit and stops.
def clock : State → Word → Nat
  | _, [] => 0
  | q, b::w => if q.B%2=0 then clock (advance q b) w + 1 else 1

theorem clock_le (q : State) (w : Word) : clock q w ≤ w.length := by
  induction w generalizing q with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [clock,List.length_cons]
    have := ih (advance q b)
    split <;> omega

theorem clock_tail (q : State) (w : Word) (k : Nat) :
    k < clock q w ↔ k<w.length ∧ first q (w.take k)=none := by
  induction w generalizing q k with
  | nil => simp [clock]
  | cons b w ih =>
    cases k with
    | zero => simp [clock,first]; split <;> omega
    | succ k =>
      by_cases even : q.B%2=0
      · simp [clock,first,even,ih]
      · simp [clock,first,even]

theorem clock_tail_flat (q : State) (hd : 0<q.d) (w : Word) (k : Nat) :
    k < clock q w ↔ k<w.length ∧ R370FirstSign.Flat q (w.take k) := by
  rw [clock_tail,R370FirstSign.none_iff _ _ hd]

-- Every prefix satisfying an arbitrary test keeps all its continuations.
theorem suffix_count (n k : Nat) (le : k≤n) (p : Word → Bool) :
    (words n).countP (fun w => p (w.take k)) = 2^(n-k)*(words k).countP p := by
  induction k generalizing n p with
  | zero =>
    by_cases h : p []=true
    · simp only [List.take_zero,h,List.countP_true,word_count,Nat.sub_zero]
      rw [show (words 0).countP p=1 by simp [words,h],Nat.mul_one]
    · have off : p []=false := by cases e : p [] <;> simp_all
      simp only [List.take_zero,off]
      have z (m : Nat) : (words m).countP (fun _ => false)=0 := by
        rw [List.countP_eq_zero]; simp
      rw [z,show (words 0).countP p=0 by simp [words,off],Nat.mul_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hl : k≤n := by omega
      simp only [words,List.countP_append,List.countP_map,Function.comp_def,List.take_succ_cons,
        Nat.succ_sub_succ_eq_sub]
      rw [ih n hl (fun w => p (false::w)), ih n hl (fun w => p (true::w)),Nat.mul_add]

private theorem sum_step (m : Nat) (f : Nat → Nat) :
    ((List.range (m+1)).map f).sum = ((List.range m).map f).sum + f m := by
  have last (l : List Nat) (x : Nat) : (l ++ [x]).sum = l.sum + x := by
    induction l with
    | nil => simp
    | cons y ys ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]
  simp [List.range_succ,last]

private theorem sum_indicators (l : List Word) (p : Word → Bool) :
    (l.map (fun x => if p x then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,Nat.add_comm]

private theorem total_add (n : Nat) (f g : Word → Nat) :
    total n (fun w => f w + g w) = total n f + total n g := by
  unfold total
  induction words n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem full_word_tail (q : State) (n k : Nat) (hk : k<n) :
    total n (fun w => if k<clock q w then 1 else 0) = 2^(n-k)*waiting q k := by
  unfold total waiting
  rw [← suffix_count n k (Nat.le_of_lt hk), ← sum_indicators]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have pos := List.count_pos_iff.mpr hw
  rw [multiplicity] at pos
  have len : w.length=n := by split at pos <;> omega
  simp only [clock_tail,len,hk,true_and,decide_eq_true_eq]

private theorem truncated (q : State) (n m : Nat) (hm : m≤n) :
    total n (fun w => min m (clock q w)) =
       ((List.range m).map (fun k => 2^(n-k)*waiting q k)).sum := by
  induction m with
  | zero =>
    have zero : ∀ l : List Word, (l.map (fun _ => (0:Nat))).sum=0 := by
      intro l; induction l <;> simp_all
    simp only [Nat.zero_min,total,zero,List.range_zero,List.map_nil,List.sum_nil]
  | succ m ih =>
    have plus (w : Word) : min (m+1) (clock q w) =
        min m (clock q w) + if m<clock q w then 1 else 0 := by split <;> omega
    simp only [plus]
    rw [total_add,ih (by omega),full_word_tail q n m hm,sum_step]

-- The sealed dyadic sum includes k=n. This last term is exactly the number
-- of words without a jump and must be removed for a clock truncated at n.
theorem clock_identity (q : State) (n : Nat) :
    total n (clock q) + waiting q n = scaled n (waiting q) := by
  have e : total n (clock q) = total n (fun w => min n (clock q w)) := by
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    have pos := List.count_pos_iff.mpr hw
    rw [multiplicity] at pos
    have len : w.length=n := by split at pos <;> omega
    rw [Nat.min_eq_right (by rw [← len]; exact clock_le q w)]
  rw [e,truncated q n n (Nat.le_refl _),scaled,sum_step,Nat.sub_self,Nat.pow_zero,Nat.one_mul]

theorem clock_bound (q : State) (hd : 0<q.d) (n : Nat) :
    total n (clock q) ≤ (R370ValuationThree.s q.d+2)*2^n := by
  apply Nat.le_trans (Nat.le_add_right _ (waiting q n))
  rw [clock_identity]
  exact scaled_bound q.d n (waiting q) (fun k _ => waiting_bound q hd k)

-- An entry receives the entire remaining word. Reaching i exactly at the
-- horizon counts as an entry of duration zero. A hold is never a new entry.
def arrivals (M i : Nat) (f : State → Word → Nat) : State → Word → Nat
  | _, [] => 0
  | q, b::w =>
    let t := step M q b
    (if q.d≠i ∧ t.d=i then f t w else 0) + arrivals M i f t w

def episodes (M i : Nat) (f : State → Word → Nat) (q : State) (w : Word) :=
  (if q.d=i then f q w else 0) + arrivals M i f q w

def entries (M i : Nat) := episodes M i (fun _ _ => 1)
def durations (M i : Nat) := episodes M i clock
def occupation (M i : Nat) (q : State) (w : Word) :=
  ((history M q w).map State.d).count i

-- If the level is held, the suffix is part of the current episode. Adding
-- its initial cost on the left balances the new start on the right.
theorem episode_step (M i : Nat) (f : State → Word → Nat) (q : State) (b : Bool) (w : Word) :
    episodes M i f q (b::w) +
        (if q.d=i ∧ (step M q b).d=i then f (step M q b) w else 0) =
      (if q.d=i then f q (b::w) else 0) + episodes M i f (step M q b) w := by
  by_cases a : q.d=i <;> by_cases e : (step M q b).d=i <;>
    simp [episodes,arrivals,a,e] <;> omega

private theorem mark_exit (M i : Nat) (q : State) (b : Bool) :
    mark M i q=(if q.d=i ∧ (step M q b).d≠i then 1 else 0) := by
  have t := R370JumpGreen.mark_iff M i q b
  have vals : mark M i q=0 ∨ mark M i q=1 := by unfold mark; split <;> omega
  split <;> omega

-- The only unpaired entry is the final one when the word ends at i.
theorem entries_exact (M i : Nat) (q : State) (w : Word) :
    entries M i q w = jumps M i q w + (if (finish M q w).d=i then 1 else 0) := by
  induction w generalizing q with
  | nil => simp [entries,episodes,arrivals,jumps,history,finish]
  | cons b w ih =>
    have e := episode_step M i (fun _ _ => 1) q b w
    change entries M i q (b::w) + (if q.d=i ∧ (step M q b).d=i then 1 else 0) =
      (if q.d=i then 1 else 0) + entries M i (step M q b) w at e
    have j : jumps M i q (b::w)=mark M i q + jumps M i (step M q b) w := by
      simp only [jumps,history,List.map_cons,List.sum_cons]
    rw [j,mark_exit M i q b,finish]
    rw [ih] at e
    by_cases start : q.d=i <;> by_cases next : (step M q b).d=i <;>
      simp [start,next] at e ⊢ <;> omega

theorem entries_bound (M i : Nat) (q : State) (w : Word) :
    entries M i q w ≤ jumps M i q w + 1 := by
  rw [entries_exact]; split <;> omega

theorem clock_step_at (M i : Nat) (hi : 0<i) (hiM : i<M)
    (q : State) (start : q.d=i) (b : Bool) (w : Word) :
    clock q (b::w) = (if (step M q b).d=i then clock (step M q b) w else 0) + 1 := by
  have h : 0<q.d ∧ q.d<M := by omega
  have stay : (advance q b).d=i ↔ q.B%2=0 := by
    rw [← start]; exact R370FirstSign.same_iff _ _ h.1
  simp only [clock,step,if_pos h,stay]
  split <;> rfl

theorem durations_exact (M i : Nat) (hi : 0<i) (hiM : i<M) (q : State) (w : Word) :
    durations M i q w = occupation M i q w := by
  induction w generalizing q with
  | nil => simp [durations,episodes,arrivals,clock,occupation,history]
  | cons b w ih =>
    have e := episode_step M i clock q b w
    change durations M i q (b::w) +
        (if q.d=i ∧ (step M q b).d=i then clock (step M q b) w else 0) =
      (if q.d=i then clock q (b::w) else 0) + durations M i (step M q b) w at e
    have o : occupation M i q (b::w) =
        occupation M i (step M q b) w + (if q.d=i then 1 else 0) := by
      simp only [occupation,history,List.map_cons,List.count_cons,beq_iff_eq]
    rw [o,← ih]
    by_cases start : q.d=i
    · rw [if_pos start,clock_step_at M i hi hiM q start] at e
      simp only [start, true_and, if_true] at e ⊢
      omega
    · simp [start] at e ⊢
      exact e

theorem total_durations (M i n : Nat) (hi : 0<i) (hiM : i<M) (q : State) :
    total n (durations M i q) = total n (occupation M i q) :=
  congrArg (total n) (funext (durations_exact M i hi hiM q))

theorem total_entries (M i n : Nat) (q : State) :
    total n (entries M i q) = R370JumpGreen.J M i n q +
      total n (fun w => if (finish M q w).d=i then 1 else 0) := by
  have e := funext (entries_exact M i q)
  rw [e,total_add]; rfl

-- At an actual arrival after a fixed prefix, all 2^n suffixes are still
-- present, with their actual offsets. The identity also applies to unit cost.
theorem arrival_suffixes (M i n : Nat) (f : State → Word → Nat) (q : State) (b : Bool) :
    total n (fun w => arrivals M i f q (b::w)) =
      (if q.d≠i ∧ (step M q b).d=i then total n (f (step M q b)) else 0) +
      total n (arrivals M i f (step M q b)) := by
  by_cases hit : q.d≠i ∧ (step M q b).d=i
  · simp only [arrivals,if_pos hit,total_add]
  · simp only [arrivals,if_neg hit,Nat.zero_add]

end R370StateClock
