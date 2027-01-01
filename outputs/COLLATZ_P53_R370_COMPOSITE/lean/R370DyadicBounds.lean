import R370ValuationThree

/-! Discrete bounds for §2. All sums use half-open ranges of natural numbers. -/
namespace R370DyadicBounds
open R370ValuationThree (s valuation count_bound)
open R370ParityPrefix (v₂ solutions)

private theorem sum_step (f : Nat → Nat) (m : Nat) :
    ((List.range (m+1)).map f).sum = ((List.range m).map f).sum + f m := by
  have last (l : List Nat) (x : Nat) : (l ++ [x]).sum = l.sum + x := by
    induction l with
    | nil => simp
    | cons y ys ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Nat.add_assoc]
  simp [List.range_succ, last]

private theorem odd (j : Nat) : v₂ ((2*j+1:Nat):Int) = 0 := by
  rw [v₂, if_pos (Or.inr (by omega))]

private theorem twice (j : Nat) (hj : 0<j) :
    v₂ ((2*j:Nat):Int) = v₂ (j:Int)+1 := by
  rw [v₂, if_neg (by omega), show ((2*j:Nat):Int)/2 = (j:Int) by omega]

private theorem val_lt (i : Nat) (hi : 0<i) : v₂ (i:Int) < i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i%2=1
    · obtain ⟨j,rfl⟩ : ∃ j, i=2*j+1 := ⟨i/2, by omega⟩
      rw [odd]
      exact hi
    · obtain ⟨j,rfl⟩ : ∃ j, i=2*j := ⟨i/2, by omega⟩
      have h' := ih j (by omega) (by omega)
      rw [twice j (by omega)]
      omega

theorem s_le (i : Nat) (hi : 0<i) : s i ≤ i+1 := by
  have h := val_lt i hi
  unfold s
  split <;> omega

theorem valuation_le (i : Nat) (hi : 0<i) : v₂ ((3:Int)^i-1) ≤ i+1 := by
  rw [show v₂ ((3:Int)^i-1) = s i from valuation i hi]
  exact s_le i hi

-- The odd terms vanish. Each even term contributes one plus the
-- valuation of its half, hence V(2j) = V(2j+1) = j + V(j).
private def V (m : Nat) : Nat := ((List.range m).map fun j => v₂ ((j+1:Nat):Int)).sum

private theorem V_step (m : Nat) : V (m+1)=V m+v₂ ((m+1:Nat):Int) :=
  sum_step (fun j => v₂ ((j+1:Nat):Int)) m

private theorem V_pairs (j : Nat) : V (2*j) = j + V j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2*j+1+1 by omega, V_step (2*j+1), V_step (2*j),
        odd, show 2*j+1+1=2*(j+1) by omega, twice (j+1) (by omega), ih, V_step j]
    omega

theorem valuation_sum (m : Nat) :
    ((List.range m).map fun j => v₂ ((j+1:Nat):Int)).sum ≤ m := by
  change V m ≤ m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases z : m=0
    · subst m; exact Nat.le_refl 0
    have h := ih (m/2) (by omega)
    have cases : m=2*(m/2) ∨ m=2*(m/2)+1 := by omega
    rcases cases with even | oddCase
    · calc
        V m = V (2*(m/2)) := congrArg V even
        _ = m/2 + V (m/2) := V_pairs _
        _ ≤ m := by omega
    · calc
        V m = V (2*(m/2)+1) := congrArg V oddCase
        _ = m/2 + V (m/2) := by rw [V_step, odd, Nat.add_zero, V_pairs]
        _ ≤ m := by omega

private theorem partial_bound (m : Nat) :
    ((List.range m).map fun j => s (j+1)+2).sum ≤ 4*m + V m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [sum_step, V_step]
    have h : s (m+1) ≤ 2+v₂ ((m+1:Nat):Int) := by
      unfold s
      split <;> omega
    omega

theorem sum_bound (m : Nat) :
    ((List.range m).map fun j => s (j+1)+2).sum ≤ 5*m := by
  have h : V m ≤ m := valuation_sum m
  exact Nat.le_trans (partial_bound m) (by omega)

-- At horizon n the kth term has numerator f(k) and denominator 2^k.
-- Scale every term by 2^n, for k = 0,…,n inclusive.
def scaled (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range (n+1)).map fun k => 2^(n-k) * f k).sum

private theorem scaled_succ (n : Nat) (f : Nat → Nat) :
    scaled (n+1) f = 2 * scaled n f + f (n+1) := by
  have dbl (m : Nat) (hm : m≤n+1) :
      ((List.range m).map fun k => 2^(n+1-k) * f k).sum =
        2 * ((List.range m).map fun k => 2^(n-k) * f k).sum := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sum_step, sum_step (fun k => 2^(n-k) * f k), ih (by omega),
          show n+1-m=n-m+1 by omega, Nat.pow_succ', Nat.mul_assoc, Nat.mul_add]
  unfold scaled
  rw [sum_step, dbl (n+1) (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.one_mul]

-- The remainder term is retained, including the boundary n = d.
theorem tails_exact (d n : Nat) :
    scaled n (fun k => 2^min k d) + 2^min n d = (min n d+2)*2^n := by
  induction n with
  | zero => simp [scaled]
  | succ n ih =>
    rw [scaled_succ]
    by_cases small : n<d
    · rw [Nat.min_eq_left (by omega : n≤d)] at ih
      rw [Nat.min_eq_left (by omega : n+1≤d), Nat.pow_succ',
          Nat.mul_left_comm (n+1+2) 2, show n+1+2=n+2+1 by omega,
          Nat.add_mul (n+2) 1, Nat.one_mul]
      omega
    · rw [Nat.min_eq_right (by omega : d≤n)] at ih
      rw [Nat.min_eq_right (by omega : d≤n+1), Nat.pow_succ' (n:=n),
          Nat.mul_left_comm (d+2) 2]
      omega

theorem tails_bound (i n : Nat) :
    scaled n (fun k => 2^min k (s i)) ≤ (s i+2)*2^n := by
  have h := tails_exact (s i) n
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq h)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.min_le_right _ _) 2)))

-- Any numerators bounded pointwise by the dyadic envelope inherit the same sum bound.
theorem scaled_bound (i n : Nat) (f : Nat → Nat)
    (hf : ∀ k, k ≤ n → f k ≤ 2^min k (s i)) :
    scaled n f ≤ (s i+2)*2^n := by
  apply Nat.le_trans _ (tails_bound i n)
  induction n with
  | zero =>
    have h := hf 0 (Nat.le_refl _)
    simpa [scaled] using h
  | succ n ih =>
    rw [scaled_succ, scaled_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (ih fun k hk => hf k (by omega)))
      (hf (n+1) (Nat.le_refl _))

theorem congruence_tails (i n : Nat) (hi : 0<i) (b : Int) :
    scaled n (solutions ((3:Int)^i-1) b) ≤ (s i+2)*2^n :=
  scaled_bound i n _ (fun k _ => count_bound i k hi b)

end R370DyadicBounds
