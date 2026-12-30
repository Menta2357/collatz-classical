import R370Occupation

/-! Finite weighted occupation at ratio 19/20. All identities and bounds
use natural numerators, with the upper endpoint of the sum included. -/
namespace R370RationalTelescope
open R370Multi (State)
open R370Occupation (O occupation_bound)
open R370DyadicBounds (s_le)

def P (i : Nat) : Nat := 40*i^2+1640*i+31920
def envelope (i : Nat) : Nat := 2*i*(i+3)

-- The additive form ensures no term can be lost to truncated subtraction.
theorem polynomial (i : Nat) : 20*P i = 40*i*(i+3) + 19*P (i+1) := by
  have sq : (i+1)^2=i^2+2*i+1 := by
    rw [Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add i i 1,Nat.one_mul,Nat.mul_one]
    omega
  unfold P
  rw [sq,Nat.mul_assoc 40 i,Nat.mul_add i i 3,← Nat.pow_two]
  omega

theorem difference (i : Nat) : 20*P i - 19*P (i+1) = 40*i*(i+3) := by
  rw [polynomial,Nat.add_sub_cancel]

theorem initial : 19*P 1 = 20*31920 := by decide

-- weighted m f has denominator 20^m, with levels i=1,...,m.
def weighted (m : Nat) (f : Nat → Nat) : Nat :=
  ((List.range m).map fun j => f (j+1)*19^(j+1)*20^(m-(j+1))).sum

private theorem sum_step (m : Nat) (f : Nat → Nat) :
    ((List.range (m+1)).map f).sum = ((List.range m).map f).sum + f m := by
  have last (l : List Nat) (x : Nat) : (l ++ [x]).sum = l.sum + x := by
    induction l with
    | nil => simp
    | cons y ys ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]
  simp [List.range_succ,last]

theorem weighted_succ (m : Nat) (f : Nat → Nat) :
    weighted (m+1) f = 20*weighted m f + f (m+1)*19^(m+1) := by
  have scale (k : Nat) (le : k≤m) :
      ((List.range k).map fun j => f (j+1)*19^(j+1)*20^(m+1-(j+1))).sum =
      20*((List.range k).map fun j => f (j+1)*19^(j+1)*20^(m-(j+1))).sum := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum_step,sum_step k (fun j => f (j+1)*19^(j+1)*20^(m-(j+1))),
          ih (by omega),Nat.mul_add 20,
          show m+1-(k+1)=m-(k+1)+1 by omega,Nat.pow_succ' (n:=m-(k+1))]
      ac_rfl
  unfold weighted
  rw [sum_step,scale m (Nat.le_refl _),Nat.sub_self,Nat.pow_zero,Nat.mul_one]

theorem carry (i : Nat) :
    20*(envelope i*19^i)+19^(i+1)*P (i+1) = 20*(19^i*P i) := by
  have poly : 20*envelope i + 19*P (i+1) = 20*P i := by
    rw [polynomial,envelope,← Nat.mul_assoc 20,← Nat.mul_assoc 20]
  calc
    _ = 19^i*(20*envelope i+19*P (i+1)) := by
      rw [Nat.pow_succ,Nat.mul_add]
      ac_rfl
    _ = _ := by rw [poly]; ac_rfl

theorem telescope (m : Nat) :
    20*weighted m envelope + 19^(m+1)*P (m+1) = 31920*20^(m+1) := by
  induction m with
  | zero =>
    rw [show weighted 0 envelope=0 by rfl,Nat.mul_zero,Nat.zero_add,Nat.pow_one,
      Nat.pow_one,initial,Nat.mul_comm]
  | succ m ih =>
    rw [weighted_succ,Nat.mul_add 20,Nat.add_assoc,carry (m+1),← Nat.mul_add,ih,
        Nat.pow_succ' (n:=m+1)]
    ac_rfl

theorem envelope_bound (m : Nat) : weighted m envelope ≤ 31920*20^m := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<20)
  calc
    20*weighted m envelope ≤ 20*weighted m envelope + 19^(m+1)*P (m+1) :=
      Nat.le_add_right _ _
    _ = 31920*20^(m+1) := telescope m
    _ = 20*(31920*20^m) := by rw [Nat.pow_succ']; ac_rfl

-- Comparison is required only on the levels actually present in the sum.
theorem weighted_compare (m C : Nat) (f g : Nat → Nat)
    (bound : ∀ i, 0<i → i≤m → f i ≤ C*g i) :
    weighted m f ≤ C*weighted m g := by
  induction m with
  | zero => simp [weighted]
  | succ m ih =>
    rw [weighted_succ,weighted_succ,Nat.mul_add C,Nat.mul_left_comm C 20,
        ← Nat.mul_assoc C (g (m+1))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun i pos hi => bound i pos (by omega))))
      (Nat.mul_le_mul_right _ (bound (m+1) (by omega) (Nat.le_refl _)))

theorem level_bound (M i n : Nat) (q : State) (bd : q.d≤M) (hi : 0<i) (hiM : i<M) :
    O M i n q ≤ 2^n*envelope i := by
  apply Nat.le_trans (occupation_bound M i n hi hiM q bd)
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.min_le_right q.d i))
    (by have := s_le i hi; omega)

-- O counts pre-step visits over all 2^n words. The common denominator for
-- the weighted average is 2^n * 20^(M-1). The sum is empty for M=0 or M=1.
def occupationNumerator (M n : Nat) (q : State) :=
  weighted (M-1) (fun i => O M i n q)

theorem occupation_compare (M n : Nat) (q : State) (bd : q.d≤M) :
    occupationNumerator M n q ≤ 2^n*weighted (M-1) envelope := by
  apply weighted_compare
  intro i hi le
  exact level_bound M i n q bd hi (by omega)

theorem occupation_with_remainder (M n : Nat) (q : State) (bd : q.d≤M) :
    20*occupationNumerator M n q + 2^n*(19^((M-1)+1)*P ((M-1)+1)) ≤
      2^n*(31920*20^((M-1)+1)) := by
  rw [← telescope (M-1),Nat.mul_add (2^n),Nat.mul_left_comm (2^n) 20]
  exact Nat.add_le_add (Nat.mul_le_mul_left 20 (occupation_compare M n q bd)) (Nat.le_refl _)

theorem weighted_occupation (M n : Nat) (q : State) (bd : q.d≤M) :
    occupationNumerator M n q ≤ 31920*(2^n*20^(M-1)) := by
  rw [Nat.mul_left_comm 31920]
  exact Nat.le_trans (occupation_compare M n q bd)
    (Nat.mul_le_mul_left _ (envelope_bound (M-1)))

end R370RationalTelescope
