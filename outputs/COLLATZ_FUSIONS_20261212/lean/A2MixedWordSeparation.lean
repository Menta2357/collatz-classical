import A2NormalizedPair

namespace CollatzCharacterBridge.A2MixedWordSeparation

open A2NormalizedPair (PairA PairB normalize normalize_relation)
open StagedCylinder (Segment)

def Pair (a : Bool) (x y : Nat) : Prop :=
  0 < x ∧ x % 2 = 1 ∧ (if a then PairB x y else PairA x y)

/-- `false` denotes (1,2), and `true` denotes (2,1). -/
inductive Run : List Bool → Nat → Nat → Prop where
  | nil (x : Nat) : Run [] x x
  | cons {a word x y z} : Pair a x y → Run word y z → Run (a :: word) x z

def pairCost (a : Bool) : Nat := if a then 7 else 5
def digit (a : Bool) : Nat := if a then 1 else 0

def cost : List Bool → Nat
  | [] => 0
  | a :: word => 9 ^ word.length * pairCost a + 8 * cost word

private theorem pair_segment {a x y} (pair : Pair a x y) :
    Segment x y 2 3 (pairCost a) := by
  obtain ⟨hp, ho, h⟩ := pair
  cases a
  · exact (A2NormalizedPair.a_certificate hp ho h).1
  · exact (A2NormalizedPair.b_certificate hp ho h).1

theorem pair_normal_book {a x y} (pair : Pair a x y) :
    8 * normalize y = 9 * normalize x + digit a := by
  have hx := normalize_relation pair.2.1
  have h := (pair_segment pair).book
  have hy : y % 2 = 1 := by
    cases a <;> obtain ⟨_, _, _, _, ho, _, _⟩ := pair.2.2 <;> exact ho
  have hy' := normalize_relation hy
  cases a <;> simp only [pairCost, digit, Bool.false_eq_true, if_false, if_true,
    Nat.reducePow] at h ⊢ <;> omega

private theorem pair_grows {a x y} (pair : Pair a x y) : normalize x < normalize y := by
  have h := pair_normal_book pair
  have hpos := A2NormalizedPair.normalized_domain pair.1 pair.2.1
  omega

private theorem pair_upper {a x y} (pair : Pair a x y) :
    8 * (normalize y + 1) ≤ 9 * (normalize x + 1) := by
  have h := pair_normal_book pair
  cases a <;> simp only [digit, Bool.false_eq_true, if_false, if_true] at h <;> omega

theorem run_grows {word x y} (run : Run word x y) (nonempty : word ≠ []) :
    normalize x < normalize y := by
  induction run with
  | nil => contradiction
  | @cons a tail x mid y pair run ih =>
      cases tail with
      | nil => cases run; exact pair_grows pair
      | cons => exact Nat.lt_trans (pair_grows pair) (ih (by simp))

theorem run_upper {word x y} (run : Run word x y) :
    8 ^ word.length * (normalize y + 1) ≤ 9 ^ word.length * (normalize x + 1) := by
  induction run with
  | nil => simp
  | @cons a tail x mid y pair run ih =>
    simp only [List.length_cons, Nat.pow_succ]
    calc
      _ = 8 * (8 ^ tail.length * (normalize y + 1)) := by ac_rfl
      _ ≤ 8 * (9 ^ tail.length * (normalize mid + 1)) := Nat.mul_le_mul_left _ ih
      _ = 9 ^ tail.length * (8 * (normalize mid + 1)) := by ac_rfl
      _ ≤ 9 ^ tail.length * (9 * (normalize x + 1)) := Nat.mul_le_mul_left _ (pair_upper pair)
      _ = _ := by ac_rfl

/-- The original book uses the genuine pair costs 5 and 7. -/
theorem run_segment {word x y} (run : Run word x y) :
    Segment x y (2 * word.length) (3 * word.length) (cost word) := by
  induction run with
  | nil => exact ⟨A2Header.Physical.refl _, by simp [cost]⟩
  | @cons a tail x mid y pair run ih =>
    have hh := StagedCylinder.compose (pair_segment pair) ih
    have h2 : 2 + 2 * tail.length = 2 * (a :: tail).length := by simp; omega
    have h3 : 3 + 3 * tail.length = 3 * (a :: tail).length := by simp; omega
    have hw : 3 ^ (2 * tail.length) * pairCost a + 2 ^ 3 * cost tail = cost (a :: tail) := by
      simp [cost, Nat.pow_mul]
    simpa only [h2, h3, hw] using hh

theorem extend_history {N x y j S B word} (history : Segment N x j S B)
    (run : Run word x y) :
    Segment N y (j + 2 * word.length) (S + 3 * word.length)
      (3 ^ (2 * word.length) * B + cost word * 2 ^ S) :=
  P5R3S5.transport history (run_segment run)

theorem append {left right x y z} (head : Run left x y) (tail : Run right y z) :
    Run (left ++ right) x z := by
  induction head with
  | nil => exact tail
  | cons p _ ih => exact Run.cons p (ih tail)

private theorem cancel_nine {w k : Nat} (hd : 8 ^ k ∣ 9 * w) : 8 ^ k ∣ w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, hu⟩ := hd
    have h' : 9 * w = 8 * (8 ^ k * u) := by
      rw [hu, Nat.pow_succ]
      ac_rfl
    have hquot : 9 * (w / 8) = 8 ^ k * u := by omega
    have hback : 8 * (w / 8) = w := by omega
    have hdiv := Nat.mul_dvd_mul (Nat.dvd_refl 8) (ih ⟨u, hquot⟩)
    simpa only [hback, Nat.pow_succ'] using hdiv

/-- Equal future words force a large separation between distinct starting
points. The comparison is between actual physical runs. -/
theorem separated {word x y u v} (left : Run word x u) (right : Run word y v)
    (lt : normalize x < normalize y) :
    8 ^ word.length ∣ normalize y - normalize x := by
  induction left generalizing y v with
  | nil => simp
  | @cons a tail x x' u stepX runX ih =>
    cases right with
    | @cons _ _ _ y' _ stepY runY =>
      have f := pair_normal_book stepX
      have g := pair_normal_book stepY
      have hlt : normalize x' < normalize y' := by omega
      have hz : 8 * (normalize y' - normalize x') = 9 * (normalize y - normalize x) := by omega
      have div := Nat.mul_dvd_mul (Nat.dvd_refl 8) (ih runY hlt)
      rw [hz, ←Nat.pow_succ'] at div
      exact cancel_nine div

/-- Both occurrences lie in the same physical orbit; the two words may
overlap. The entry, prior prefix, gap and shared word remain explicit. -/
theorem repeated_bound {earlier gap word : List Bool} {x a b u v : Nat}
    (toA : Run earlier x a) (between : Run gap a b)
    (nonempty : gap ≠ []) (first : Run word a u) (second : Run word b v) :
    8 ^ ((earlier ++ gap).length + word.length) <
      9 ^ (earlier ++ gap).length * (normalize x + 1) := by
  have lt := run_grows between nonempty
  have hd := separated first second lt
  have diff : 8 ^ word.length ≤ normalize b - normalize a := Nat.le_of_dvd (by omega) hd
  have hs : 8 ^ word.length < normalize b + 1 := Nat.lt_succ_of_le
    (Nat.le_trans diff (Nat.sub_le _ _))
  have h := Nat.mul_lt_mul_of_pos_left (k := 8 ^ (earlier ++ gap).length) hs
    (Nat.pow_pos (by decide : 0 < 8))
  rw [←Nat.pow_add] at h
  exact Nat.lt_of_lt_of_le h (run_upper (append toA between))

/-- A shorter gap gives a stronger bound on a repeated word. -/
theorem repeated_gap_bound {earlier gap word : List Bool} {x a b u v : Nat}
    (toA : Run earlier x a) (between : Run gap a b)
    (nonempty : gap ≠ []) (first : Run word a u) (second : Run word b v) :
    8 ^ (earlier.length + gap.length + word.length) ≤
      9 ^ earlier.length * (9 ^ gap.length - 8 ^ gap.length) * (normalize x + 1) := by
  have lt := run_grows between nonempty
  have diff : 8 ^ word.length ≤ normalize b - normalize a :=
    Nat.le_of_dvd (by omega) (separated first second lt)
  let D := 8 ^ gap.length
  let M := 9 ^ gap.length
  have gapBound : D * (normalize b - normalize a) ≤ (M - D) * (normalize a + 1) := by
    have hu := run_upper between
    change D * (normalize b + 1) ≤ M * (normalize a + 1) at hu
    rw [Nat.mul_sub, Nat.sub_mul]
    have f := Nat.sub_le_sub_right hu (D * (normalize a + 1))
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_sub_add_right] using f
  calc
    _ = 8 ^ earlier.length * (D * 8 ^ word.length) := by
      rw [Nat.pow_add, Nat.pow_add]
      dsimp [D]
      ac_rfl
    _ ≤ 8 ^ earlier.length * (D * (normalize b - normalize a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ diff)
    _ ≤ 8 ^ earlier.length * ((M - D) * (normalize a + 1)) := Nat.mul_le_mul_left _ gapBound
    _ = (M - D) * (8 ^ earlier.length * (normalize a + 1)) := by ac_rfl
    _ ≤ (M - D) * (9 ^ earlier.length * (normalize x + 1)) :=
      Nat.mul_le_mul_left _ (run_upper toA)
    _ = _ := by dsimp [M,D]; ac_rfl

/-- Exact recurrence of an infinite suffix is impossible between any two
distinct checkpoints of one mixed phase. -/
theorem suffixes_differ {earlier gap : List Bool} {x a b : Nat}
    (toA : Run earlier x a) (between : Run gap a b) (nonempty : gap ≠ []) :
    ∃ h : Nat, ¬ ∃ word u v, word.length = h ∧ Run word a u ∧ Run word b v := by
  let limit := 9 ^ (earlier ++ gap).length * (normalize x + 1)
  refine ⟨limit, ?_⟩
  rintro ⟨word, u, v, hlen, first, second⟩
  have h := repeated_bound toA between nonempty first second
  change 8 ^ ((earlier ++ gap).length + word.length) < limit at h
  rw [hlen] at h
  have hl := Nat.lt_pow_self (n := limit) (by decide : 1 < 8)
  have hm : 8 ^ limit ≤ 8 ^ ((earlier ++ gap).length + limit) :=
    Nat.pow_le_pow_right (by decide : 0 < 8) (by omega)
  omega

private theorem least_source {x y a w : Nat} (hy : y % 2 = 1)
    (low : 1 ≤ a) (high : a ≤ 2) (edge : 3*x+1=2^a*y)
    (oddSource : w % 2 = 1) (meet : step w = y) : x ≤ w := by
  obtain ⟨b,hb,hfactor⟩ := P5R3S5.actual_step_factor w oddSource
  rw [meet] at hfactor
  have order : a ≤ b := by
    by_cases h : a ≤ b
    · exact h
    have e1 : a = 2 := by omega
    have e2 : b = 1 := by omega
    rw [e1] at edge
    rw [e2] at hfactor
    change 3*x+1=4*y at edge
    change 3*w+1=2*y at hfactor
    omega
  have h := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) order)
  omega

private theorem shallow_of_factors {x y z e f N} (hx : 0 < x) (ho : x % 2 = 1)
    (hz : 0 < z) (hzo : z % 2 = 1) (hy : 0 < y) (hyo : y % 2 = 1)
    (he : 1 ≤ e) (he' : e ≤ 2) (hf : 1 ≤ f) (hf' : f ≤ 2)
    (eqZ : 3*x+1=2^e*z) (eqY : 3*z+1=2^f*y) (floor : N ≤ x)
    (high : 4*N ≤ 3*x+1) (grow : x ≤ y) :
    step x = z ∧ step z = y ∧ N ≤ z ∧ N ≤ y ∧
      ∀ w : Nat, w % 2 = 1 → (step w = z ∨ step w = y) → N ≤ w := by
  have hv := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) he')
  have hzN : N ≤ z := by omega
  refine ⟨A2Header.physical_endpoint (A2Header.Physical.edge hx ho hz hzo (by omega) eqZ),
    A2Header.physical_endpoint (A2Header.Physical.edge hz hzo hy hyo (by omega) eqY),
    hzN, Nat.le_trans floor grow, ?_⟩
  intro w hwo hit
  cases hit with
  | inl h => exact Nat.le_trans floor (least_source hzo he he' eqZ hwo h)
  | inr h => exact Nat.le_trans hzN (least_source hyo hf hf' eqY hwo h)

/-- At this entry height, neither physical return drops below N and neither
terminal admits a positive odd source below N in one return. -/
theorem shallow_barrier {a x y N} (pair : Pair a x y) (floor : N ≤ x)
    (high : 4*N ≤ 3*x+1) :
    ∃ z, step x = z ∧ step z = y ∧ N ≤ z ∧ N ≤ y ∧
      ∀ w : Nat, w % 2 = 1 → (step w = z ∨ step w = y) → N ≤ w := by
  have hx := pair.1
  have ho := pair.2.1
  have g := (pair_segment pair).book
  cases a
  · obtain ⟨z,hz,hzo,hy,hyo,eqZ,eqY⟩ := pair.2.2
    exact ⟨z, shallow_of_factors (e:=1) (f:=2) hx ho hz hzo hy hyo
      (by decide) (by decide) (by decide) (by decide) eqZ eqY floor high (by
        change 8*y=9*x+5 at g
        omega)⟩
  · obtain ⟨z,hz,hzo,hy,hyo,eqZ,eqY⟩ := pair.2.2
    exact ⟨z, shallow_of_factors (e:=2) (f:=1) hx ho hz hzo hy hyo
      (by decide) (by decide) (by decide) (by decide) eqZ eqY floor high (by
        change 8*y=9*x+7 at g
        omega)⟩

/-- The first `k` returns of a mixed word are actual iterates, including
interior returns. This separates the one-return obstruction from the
possibility of a deeper paid source. -/
theorem run_shallow_barrier {word x y N} (run : Run word x y) (floor : N ≤ x)
    (high : 4*N ≤ 3*x+1) (k : Nat) (hp : 0 < k) (hk : k ≤ 2*word.length) :
    N ≤ orbit x k ∧ (∀ w : Nat, w % 2 = 1 → step w = orbit x k → N ≤ w) := by
  induction run generalizing k with
  | nil => simp only [List.length_nil, Nat.mul_zero] at hk; omega
  | @cons a tail x mid y pair _ ih =>
    obtain ⟨z,hz,hy,hzN,hyN,barrier⟩ := shallow_barrier pair floor high
    have equal : orbit x 2 = mid := A2Header.physical_endpoint (pair_segment pair).physical
    have grow := (pair_segment pair).book
    have bound : 4*N ≤ 3*mid+1 := by
      cases a
      · change 8*mid=9*x+5 at grow
        omega
      · change 8*mid=9*x+7 at grow
        omega
    by_cases h1 : k = 1
    · subst k
      change N ≤ step x ∧ (∀ w : Nat, w % 2 = 1 → step w = step x → N ≤ w)
      rw [hz]
      exact ⟨hzN, fun w hwo hit => barrier w hwo (Or.inl hit)⟩
    by_cases h2 : k = 2
    · subst k
      rw [equal]
      exact ⟨hyN, fun w hwo hit => barrier w hwo (Or.inr hit)⟩
    have remaining : k-2 ≤ 2*tail.length := by simp only [List.length_cons] at hk; omega
    have index : 2 + (k-2) = k := by omega
    have eq : orbit x k = orbit mid (k-2) := by
      calc
        orbit x k = orbit x (2 + (k-2)) := congrArg (orbit x) index.symm
        _ = orbit mid (k-2) := by rw [orbit_add, equal]
    rw [eq]
    exact ih hyN bound (k-2) (by omega) remaining

/-- The three weak entries have enough height for the obstruction. The
parent certificates use 46/72 to V, 5/7 to P, then (2^i,1). -/
theorem weak_entry_floor {N V P x i L C : Nat} (small : i ≤ 2)
    (origin : Segment N V 46 72 L) (opening : Segment V P 5 7 251)
    (weak : Segment P x (i+1) (2*i+1) C) : 2*N ≤ x := by
  have hb := origin.book
  simp only [Nat.reducePow] at hb
  have hv : 5*N ≤ 3*V := by omega
  have hP := opening.book
  simp only [Nat.reducePow] at hP
  have pFloor : 3*N ≤ P := by omega
  have hw := weak.book
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at hw <;> omega

theorem weak_mixed_barrier {N V P x y i L C : Nat} {word : List Bool} (small : i ≤ 2)
    (origin : Segment N V 46 72 L) (opening : Segment V P 5 7 251)
    (weak : Segment P x (i+1) (2*i+1) C) (run : Run word x y)
    (k : Nat) (positive : 0 < k) (within : k ≤ 2*word.length) :
    N ≤ orbit N (52+i+k) ∧
      (∀ w : Nat, w % 2 = 1 → step w = orbit N (52+i+k) → N ≤ w) := by
  have full := StagedCylinder.compose (StagedCylinder.compose origin opening) weak
  have loc := A2Header.physical_endpoint full.physical
  rw [show 46+5+(i+1)=52+i by omega] at loc
  rw [orbit_add, loc]
  have floor := weak_entry_floor small origin opening weak
  exact run_shallow_barrier run (by omega) (by omega) k positive within

end CollatzCharacterBridge.A2MixedWordSeparation
