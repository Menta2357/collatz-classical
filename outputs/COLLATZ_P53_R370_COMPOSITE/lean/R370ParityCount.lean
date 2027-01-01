import R370ParityPrefix

namespace R370ParityPrefix

-- Count representatives u in [0,limit). Coefficients and offsets may be negative.
def countBelow (c b : Int) (n limit : Nat) : Nat :=
  (List.range limit).countP (fun u : Nat => decide ((2:Int)^n ∣ c*u+b))

def solutions (c b : Int) (n : Nat) : Nat := countBelow c b n (2^n)

private theorem next_pair (c b : Int) (n m : Nat) :
    countBelow c b n (m+1) =
    countBelow c b n m + if (2:Int)^n ∣ c*m+b then 1 else 0 := by
  simp [countBelow, List.range_succ, List.countP_append, List.countP_cons]

private theorem half (x b : Int) (n : Nat) :
    (2:Int)^(n+1) ∣ 2*x+b ↔ b%2=0 ∧ (2:Int)^n ∣ x+b/2 := by
  rw [Int.pow_succ']
  by_cases h : 2 ∣ b
  · obtain ⟨k,rfl⟩ := h
    rw [← Int.mul_add,Int.mul_dvd_mul_iff_left (by decide : (2:Int)≠0),
        show (2*k)%2=0 by omega, show 2*k/2=k by omega]
    simp
  · have off : ¬2*2^n ∣ 2*x+b := by
      intro d
      have := Int.dvd_trans (Int.dvd_mul_right _ _) d
      omega
    exact iff_of_false off (fun k => h (Int.dvd_iff_emod_eq_zero.mpr k.1))

-- Exactly one of the two low bits can give a solution when c is odd.
private theorem pair_count (c b : Int) (odd : c%2=1) (n m : Nat) :
    countBelow c b (n+1) (2*m) =
      countBelow c (if b%2=0 then b/2 else (c+b)/2) n m := by
  induction m with
  | zero => simp [countBelow]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, next_pair, next_pair, ih,
        next_pair _ _ n m]
    simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl,Int.natCast_one,
      Int.mul_add,Int.mul_one,Int.add_assoc]
    rw [Int.mul_left_comm c 2]
    simp only [half]
    by_cases h : b%2=0
    · simp [h, show (c+b)%2≠0 by omega]
    · simp [h, show (c+b)%2=0 by omega]

theorem odd_count (c b : Int) (odd : c%2=1) (n k : Nat) :
    countBelow c b n (2^(n+k)) = 2^k := by
  induction n generalizing b with
  | zero => simp [countBelow, List.countP_eq_length, Int.one_dvd]
  | succ n ih =>
    rw [Nat.succ_add, Nat.pow_succ', pair_count c b odd n, ih]

private theorem split_pow (s k : Nat) : (2:Int)^(s+k)=2^s*2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ 2 k,Int.mul_assoc]

private theorem pow_dvd (s k : Nat) (le : s≤k) : (2:Int)^s ∣ 2^k :=
  ⟨2^(k-s),by rw [← split_pow, Nat.add_sub_of_le le]⟩

-- The factorisation c = 2^s*q with q odd witnesses the valuation s.
theorem scaled_count (s n : Nat) (q b : Int) (odd : q%2=1) :
    solutions (2^s*q) b n = if (2:Int)^min n s ∣ b then 2^min n s else 0 := by
  have div (j : Nat) (le : j≤s) (u : Nat) : (2:Int)^j ∣ 2^s*q*u :=
    Int.dvd_trans (Int.dvd_trans (pow_dvd _ _ le) (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)
  split
  next ok =>
    by_cases small : n≤s
    · rw [Nat.min_eq_left small] at *
      unfold solutions countBelow
      rw [List.countP_eq_length.mpr, List.length_range]
      intro u _
      exact decide_eq_true (Int.dvd_add (div _ small u) ok)
    · have le : s≤n := by omega
      rw [Nat.min_eq_right le] at *
      obtain ⟨z,rfl⟩ := ok
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      unfold solutions
      rw [← odd_count q z odd k s,Nat.add_comm k s]
      apply List.countP_congr
      intro u _
      simp only [decide_eq_true_eq,split_pow,Int.mul_assoc,← Int.mul_add]
      exact Int.mul_dvd_mul_iff_left (Int.pow_ne_zero (by decide : (2:Int)≠0))
  next off =>
    apply List.countP_eq_zero.mpr
    intro u _ h
    exact off ((Int.dvd_add_right (div _ (Nat.min_le_right n s) u)).mp
      (Int.dvd_trans (pow_dvd _ _ (Nat.min_le_left n s)) (of_decide_eq_true h)))

-- The value at zero is a convention, never used in the formula.
def v₂ (c : Int) : Nat :=
  if c=0 ∨ c%2=1 then 0 else v₂ (c/2) + 1
termination_by c.natAbs
decreasing_by omega

theorem factor (c : Int) (nz : c≠0) : ∃ q : Int, q%2=1 ∧ c=2^(v₂ c)*q := by
  rw [v₂]
  split
  next h => exact ⟨c, h.resolve_left nz, by simp⟩
  next h =>
    obtain ⟨q,odd,e⟩ := factor (c/2) (by omega)
    refine ⟨q,odd,?_⟩
    rw [Int.pow_succ',Int.mul_assoc,← e]
    omega
termination_by c.natAbs
decreasing_by omega

theorem solution_count (c b : Int) (nz : c≠0) (n : Nat) :
    solutions c b n =
      if (2:Int)^min n (v₂ c) ∣ b then 2^min n (v₂ c) else 0 := by
  obtain ⟨q,odd,h⟩ := factor c nz
  exact (congrArg (fun x => solutions x b n) h).trans (scaled_count _ _ _ _ odd)

-- Substitute x = x₀ + a*u. The odd slope a does not change the count.
theorem odd_slope (c b x₀ a : Int) (nz : c≠0) (ha : a%2=1) (n : Nat) :
    ((List.range (2^n)).filter (fun u : Nat =>
        decide ((2:Int)^n ∣ c*(x₀+a*u)+b))).length =
      if (2:Int)^min n (v₂ c) ∣ b then 2^min n (v₂ c) else 0 := by
  obtain ⟨q,odd,e⟩ := factor c nz
  have ha' : (q*a)%2=1 := by rw [Int.mul_emod,odd,ha]; decide
  have shift : (2:Int)^min n (v₂ c) ∣ c*x₀ :=
    Int.dvd_trans (pow_dvd _ _ (Nat.min_le_right _ _))
      (Int.dvd_trans (show (2:Int)^(v₂ c) ∣ c from ⟨q,e⟩) (Int.dvd_mul_right _ _))
  have red := scaled_count (v₂ c) n (q*a) (c*x₀+b) ha'
  simp only [Int.dvd_add_right shift] at red
  rw [← red, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro u _
  have E : c*(x₀+a*u)+b = 2^(v₂ c)*(q*a)*u+(c*x₀+b) := by
    rw [← Int.mul_assoc _ q a, ← e, Int.mul_add,Int.mul_assoc c a]
    omega
  rw [E]

end R370ParityPrefix
