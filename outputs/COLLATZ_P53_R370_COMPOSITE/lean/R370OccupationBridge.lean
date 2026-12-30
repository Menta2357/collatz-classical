import R370PotentialTree

namespace R370OccupationBridge
open R370Multi (State)
open R370JumpGreen (step history)
open R370FiniteWalk (Word words total word_count)
open R370StateClock (occupation)
open R370Occupation (O)
open R370RationalTelescope (weighted weighted_succ occupationNumerator)
open R370PotentialTree (C costAt interior)
open R370PotentialDrift (weight)
open R370RationalMajorant (r)

theorem branches (n : Nat) (f : Word → Nat) :
    total (n+1) f = total n (fun w => f (false::w)) + total n (fun w => f (true::w)) := by
  unfold total
  rw [words,List.map_append,List.sum_append,List.map_map,List.map_map]
  rfl

theorem total_add (n : Nat) (f g : Word → Nat) :
    total n (fun w => f w+g w) = total n f+total n g := by
  unfold total
  induction words n with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem total_const (n c : Nat) : total n (fun _ => c) = 2^n*c := by
  change ((words n).map (Function.const Word c)).sum=_
  rw [List.map_const,List.sum_replicate_nat,word_count]

theorem occ_cons (M i : Nat) (s : State) (b : Bool) (w : Word) :
    occupation M i s (b::w) = (if s.d=i then 1 else 0)+occupation M i (step M s b) w := by
  unfold occupation
  simp [history,List.count_cons,Nat.add_comm]

theorem O_rec (M i n : Nat) (s : State) :
    O M i (n+1) s = 2^(n+1)*(if s.d=i then 1 else 0)+
      O M i n (step M s false)+O M i n (step M s true) := by
  unfold O
  rw [branches]
  have h (b : Bool) : total n (fun w => occupation M i s (b::w)) =
      2^n*(if s.d=i then 1 else 0)+total n (occupation M i (step M s b)) := by
    simp_rw [occ_cons]
    rw [total_add,total_const]
  rw [h false,h true,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
  omega

theorem weighted_add (m : Nat) (f g : Nat → Nat) :
    weighted m (fun i => f i+g i)=weighted m f+weighted m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [weighted_succ,weighted_succ m f,weighted_succ m g,ih,Nat.mul_add,Nat.add_mul]
    omega

theorem weighted_scale (m k : Nat) (f : Nat → Nat) :
    weighted m (fun i => k*f i)=k*weighted m f := by
  induction m with
  | zero => simp [weighted]
  | succ m ih =>
    rw [weighted_succ,weighted_succ m f,ih,Nat.mul_add]
    ac_rfl

theorem indicator (m j : Nat) :
    weighted m (fun i => if j=i then 1 else 0) =
      if 0<j ∧ j≤m then 19^j*20^(m-j) else 0 := by
  induction m with
  | zero => simp [weighted]; omega
  | succ m ih =>
    rw [weighted_succ,ih]
    by_cases hj : j=m+1
    · subst j
      simp
    · rw [if_neg hj,Nat.zero_mul,Nat.add_zero]
      by_cases h : 0<j ∧ j≤m
      · rw [if_pos h,if_pos (by omega : 0<j ∧ j≤m+1),
            show m+1-j=(m-j)+1 by omega,Nat.pow_succ]
        ac_rfl
      · rw [if_neg h,if_neg (by omega : ¬(0<j ∧ j≤m+1)),Nat.mul_zero]

theorem numerator_rec (M n : Nat) (s : State) :
    occupationNumerator M (n+1) s =
      2^(n+1)*(if 0<s.d ∧ s.d<M then 19^s.d*20^(M-1-s.d) else 0)+
      occupationNumerator M n (step M s false)+
      occupationNumerator M n (step M s true) := by
  unfold occupationNumerator
  simp_rw [O_rec]
  rw [weighted_add,weighted_add,weighted_scale,indicator]
  have h : (0<s.d ∧ s.d≤M-1) ↔ (0<s.d ∧ s.d<M) := by omega
  simp only [h]

theorem weighted_zero (m : Nat) : weighted m (fun _ => 0)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [weighted_succ,ih]; simp

theorem cost_scaled (M : Nat) (s : State) :
    costAt M s*(20:ℚ)^(M-1) =
      ((if 0<s.d ∧ s.d<M then 19^s.d*20^(M-1-s.d) else 0 : Nat):ℚ) := by
  unfold costAt interior weight r
  by_cases h : 0<s.d ∧ s.d<M
  · rw [if_pos h,if_pos h,div_pow]; push_cast
    have d : M-1=s.d+(M-1-s.d) := by omega
    rw [d,pow_add]
    field_simp
    ring
  · simp [h]

theorem numerator_zero (M : Nat) (s : State) : occupationNumerator M 0 s=0 := by
  unfold occupationNumerator O total occupation
  simp [words,history,weighted_zero]

theorem C_scaled (M n : Nat) (s : State) :
    C M n s*(20:ℚ)^(M-1)*(2:ℚ)^n =
      (occupationNumerator M n s:ℚ) := by
  induction n generalizing s with
  | zero => simp [C,numerator_zero]
  | succ n ih =>
    rw [C,numerator_rec]
    push_cast
    have h := cost_scaled M s
    have h0 := ih (step M s false)
    have h1 := ih (step M s true)
    rw [pow_succ]
    by_cases hh : 0<s.d ∧ s.d<M
    · simp [hh] at h ⊢
      linear_combination (2:ℚ)^(n+1)*h + h0+h1
    · simp [hh] at h ⊢
      rw [h]
      linear_combination h0+h1

theorem cost_bound (M n : Nat) (s : State) (bd : s.d≤M) :
    C M n s≤31920 := by
  have h := R370RationalTelescope.weighted_occupation M n s bd
  have hc : (occupationNumerator M n s:ℚ)≤31920*((2:ℚ)^n*(20:ℚ)^(M-1)) := by exact_mod_cast h
  rw [←C_scaled M n s] at hc
  have p : 0<(20:ℚ)^(M-1)*(2:ℚ)^n := by positivity
  apply le_of_mul_le_mul_right _ p
  calc
    C M n s*((20:ℚ)^(M-1)*(2:ℚ)^n) = C M n s*(20:ℚ)^(M-1)*(2:ℚ)^n := by ring
    _ ≤ 31920*((2:ℚ)^n*(20:ℚ)^(M-1)) := hc
    _ = _ := by ring

theorem uniform_telescope (M n : Nat) (s : State) (Q : ℚ) (bd : s.d≤M)
    (hq : 0≤Q) (hc : R370PotentialDrift.potentialSq s≤Q^2) :
    R370PotentialTree.E M n s Q≤Q+31920 :=
  le_trans (R370PotentialTree.finite_telescope M n s Q hq hc)
    (add_le_add_left (cost_bound M n s bd) Q)

def totalRat (n : Nat) (f : Word → ℚ) : ℚ := ((words n).map f).sum

theorem rat_branches (n : Nat) (f : Word → ℚ) :
    totalRat (n+1) f=totalRat n (fun w => f (false::w))+
      totalRat n (fun w => f (true::w)) := by
  unfold totalRat
  rw [words,List.map_append,List.sum_append,List.map_map,List.map_map]
  rfl

theorem E_scaled (M n : Nat) (s : State) (Q : ℚ) :
    R370PotentialTree.E M n s Q*(2:ℚ)^n =
      totalRat n (R370PotentialTree.finalQ M s Q) := by
  induction n generalizing s Q with
  | zero => simp [R370PotentialTree.E,totalRat,words,R370PotentialTree.finalQ]
  | succ n ih =>
    rw [R370PotentialTree.E,rat_branches,pow_succ]
    simp only [R370PotentialTree.finalQ]
    rw [←ih (step M s false) (R370PotentialTree.stepQ M s false Q),
        ←ih (step M s true) (R370PotentialTree.stepQ M s true Q)]
    ring

theorem finite_majorant_total (M n : Nat) (s : State) (Q : ℚ)
    (bd : s.d≤M) (hq : 0≤Q) (hc : R370PotentialDrift.potentialSq s≤Q^2) :
    totalRat n (R370PotentialTree.finalQ M s Q) ≤ (Q+31920)*(2:ℚ)^n := by
  rw [←E_scaled]
  exact mul_le_mul_of_nonneg_right (uniform_telescope M n s Q bd hq hc) (by positivity)

end R370OccupationBridge
