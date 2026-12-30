import R370UnboundedExcursion

namespace R370ReturnTail
open R370Multi (State)
open R370JumpGreen (step finish history step_le absorbed byEnd)
open R370UnboundedExcursion (step0 finish0 same_step)
open R370FiniteWalk (Word words total)
open R370OccupationBridge (branches total_add total_const occ_cons)
open R370StateClock (occupation)
open R370Occupation (O occupation_bound)
open R370DyadicBounds (sum_bound)
open R370ValuationThree (s)

def survive (n : Nat) (q : State) : Nat :=
  total n (fun w => if 0<(finish0 q w).d then 1 else 0)
def insideEnd (M n : Nat) (q : State) : Nat :=
  total n (fun w => if 0<(finish M q w).d ∧ (finish M q w).d<M then 1 else 0)

theorem finish_le (M : Nat) (q : State) (w : Word) (bd : q.d≤M) :
    (finish M q w).d≤M := by
  induction w generalizing q with
  | nil => exact bd
  | cons b w ih => exact ih _ (step_le M q b bd)

theorem zero_transport (M : Nat) (q : State) (w : Word) (bd : q.d≤M)
    (hz : (finish M q w).d=0) :
    (finish0 q w).d=0 := by
  induction w generalizing q with
  | nil => exact hz
  | cons b w ih =>
    by_cases h : q.d<M
    · simp only [finish,finish0] at *
      rw [←same_step M q b h]
      exact ih _ (step_le M q b bd) hz
    · have he : q.d=M := by omega
      rw [absorbed M q (b::w) (.inr he)] at hz
      have freeze (w : Word) : finish0 q w=q := by
        induction w with
        | nil => rfl
        | cons b w ih => simp [finish0,step0,hz,ih]
      rw [freeze, hz]

theorem total_le_length (n : Nat) (f g : Word → Nat)
    (h : ∀ w, w.length=n → f w≤g w) :
    total n f≤total n g := by
  induction n generalizing f g with
  | zero => simpa [total,words] using h [] rfl
  | succ n ih =>
    rw [branches,branches n g]
    exact Nat.add_le_add (ih _ _ (fun w hw=>h (false::w) (by simp [hw])))
                         (ih _ _ (fun w hw=>h (true::w) (by simp [hw])))

theorem total_scale (n c : Nat) (f : Word → Nat) :
    total n (fun w=>c*f w)=c*total n f := by
  induction n generalizing f with
  | zero => simp [total,words]
  | succ n ih =>
    rw [branches,branches n f,ih,ih,Nat.mul_add]

theorem survivor_split (M n : Nat) (q : State) (bd : q.d≤M) (posM : 0<M) :
    survive n q ≤ byEnd M n q+insideEnd M n q := by
  unfold survive byEnd insideEnd
  rw [←total_add]
  apply total_le_length
  intro w _
  have b := finish_le M q w bd
  by_cases z : (finish M q w).d=0
  · have z0 := zero_transport M q w bd z
    simp [z,z0,show M≠0 by omega,show (0:Nat)≠M by omega]
  · by_cases eq : (finish M q w).d=M
    · simp [eq]; split <;> decide
    · have h : 0<(finish M q w).d ∧ (finish M q w).d<M := by omega
      simp [h,eq]; split <;> decide

def levelSum (m : Nat) (f : Nat → Nat) : Nat :=
  ((List.range m).map fun j => f (j+1)).sum

theorem level_succ (m : Nat) (f : Nat → Nat) :
    levelSum (m+1) f=levelSum m f+f (m+1) := by
  simp [levelSum,List.range_succ,List.map_append,List.sum_append]

theorem level_add (m : Nat) (f g : Nat → Nat) :
    levelSum m (fun i=>f i+g i)=levelSum m f+levelSum m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [level_succ,ih,level_succ m f,level_succ m g]; omega

theorem level_scale (m k : Nat) (f : Nat → Nat) :
    levelSum m (fun i=>k*f i)=k*levelSum m f := by
  induction m with
  | zero => simp [levelSum]
  | succ m ih => rw [level_succ,ih,level_succ m f,Nat.mul_add]

theorem level_mono (m : Nat) (f g : Nat → Nat)
    (h : ∀ i, 0<i → i≤m → f i≤g i) : levelSum m f≤levelSum m g := by
  induction m with
  | zero => simp [levelSum]
  | succ m ih =>
    rw [level_succ,level_succ m g]
    exact Nat.add_le_add (ih (fun i hi hm=>h i hi (by omega))) (h _ (by omega) (by omega))

theorem level_indicator (m j : Nat) :
    levelSum m (fun i=>if j=i then 1 else 0) = if 0<j ∧ j≤m then 1 else 0 := by
  induction m with
  | zero => simp [levelSum]; omega
  | succ m ih =>
    rw [level_succ,ih]
    by_cases hj : j=m+1
    · subst j; simp
    · by_cases h : 0<j ∧ j≤m
      · simp [h,hj,show 0<j ∧ j≤m+1 by omega]
      · simp [h,hj,show ¬(0<j ∧ j≤m+1) by omega]

theorem inside_initial (M : Nat) (q : State) (w : Word) (bd : q.d≤M)
    (h : 0<(finish M q w).d ∧ (finish M q w).d<M) :
    0<q.d ∧ q.d<M := by
  by_contra hn
  have he : q.d=0 ∨ q.d=M := by omega
  rw [absorbed M q w he] at h
  exact hn h

theorem word_cost (M : Nat) (q : State) (w : Word) (bd : q.d≤M)
    (h : 0<(finish M q w).d ∧ (finish M q w).d<M) :
    w.length≤levelSum (M-1) (fun i=>occupation M i q w) := by
  induction w generalizing q with
  | nil => simp
  | cons b w ih =>
    have hi := inside_initial M q (b::w) bd h
    have hh := ih (step M q b) (step_le M q b bd) h
    simp_rw [occ_cons]
    rw [level_add,level_indicator,if_pos (by omega : 0<q.d ∧ q.d≤M-1)]
    simp only [List.length_cons]
    omega

theorem totals_swap (m n : Nat) (f : Nat→Word→Nat) :
    total n (fun w=>levelSum m (fun i=>f i w)) =
       levelSum m (fun i=>total n (f i)) := by
  induction m with
  | zero => simp [levelSum,total_const]
  | succ m ih =>
    simp_rw [level_succ]
    rw [total_add,ih]

theorem inside_cost (M n : Nat) (q : State) (bd : q.d≤M) :
    n*insideEnd M n q≤levelSum (M-1) (fun i=>O M i n q) := by
  unfold insideEnd O
  rw [←total_scale,←totals_swap]
  apply total_le_length
  intro w hw
  by_cases h : 0<(finish M q w).d ∧ (finish M q w).d<M
  · rw [if_pos h,Nat.mul_one,←hw]
    exact word_cost M q w bd h
  · simp [h]

theorem occupation_total (M n : Nat) (q : State) (bd : q.d≤M) :
    levelSum (M-1) (fun i=>O M i n q)≤2^n*(10*q.d*(M-1)) := by
  have h : levelSum (M-1) (fun i=>O M i n q)≤
      levelSum (M-1) (fun i=>2^n*(2*q.d*(s i+2))) := by
    apply level_mono
    intro i hi hm
    exact (occupation_bound M i n hi (by omega) q bd).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.min_le_left q.d i))))
  rw [level_scale,level_scale] at h
  have hs : levelSum (M-1) (fun i=>s i+2)≤5*(M-1) := sum_bound _
  calc
    _ ≤ 2^n*(2*q.d*levelSum (M-1) (fun i=>s i+2)) := h
    _ ≤ 2^n*(2*q.d*(5*(M-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ring

theorem survive_tail (M n : Nat) (q : State) (bd : q.d≤M) (posM : 0<M) :
    n*M*survive n q ≤ 2^n*q.d*(n+10*M*(M-1)) := by
  have split := survivor_split M n q bd posM
  have exit := R370JumpGreen.by_end_bound M n q bd
  have inside := (inside_cost M n q bd).trans (occupation_total M n q bd)
  calc
    n*M*survive n q ≤ n*M*(byEnd M n q+insideEnd M n q) := Nat.mul_le_mul_left _ split
    _ = n*(M*byEnd M n q)+M*(n*insideEnd M n q) := by ring
    _ ≤ n*(2^n*q.d)+M*(2^n*(10*q.d*(M-1))) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ exit) (Nat.mul_le_mul_left _ inside)
    _ = _ := by ring

-- For any desired fence M, all horizons n≥M² give an explicit
-- finite bound. No need to introduce an infinite probability space.
theorem square_horizon_tail (M n : Nat) (q : State)
    (bd : q.d≤M) (posM : 0<M) (hn : M^2≤n) :
    M*survive n q ≤ 11*2^n*q.d := by
  have hn0 : 0<n := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ hn0
  have h : 10*M*(M-1)≤10*n := by
    have h' : M*(M-1)≤M*M := Nat.mul_le_mul_left M (by omega)
    rw [Nat.pow_two] at hn
    calc
      _ = 10*(M*(M-1)) := by ring
      _ ≤ 10*(M*M) := Nat.mul_le_mul_left 10 h'
      _ ≤ _ := Nat.mul_le_mul_left 10 hn
  calc
    n*(M*survive n q) = n*M*survive n q := by ring
    _ ≤ 2^n*q.d*(n+10*M*(M-1)) := survive_tail M n q bd posM
    _ ≤ 2^n*q.d*(11*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

def positiveSurvive (n : Nat) (q : State) : Nat :=
  survive n (R370Multi.child q 0)+survive n (R370Multi.child q 1)

theorem positive_tail (M n : Nat) (q : State) (hd : q.d=0)
    (posM : 0<M) (hn : M^2≤n) :
    M*positiveSurvive n q ≤ 11*2^(n+1) := by
  have h0 := R370UnboundedExcursion.child_height_le q false
  have h1 := R370UnboundedExcursion.child_height_le q true
  have h0' : (R370Multi.child q 0).d≤1 := by simpa [hd] using h0
  have h1' : (R370Multi.child q 1).d≤1 := by simpa [hd] using h1
  unfold positiveSurvive
  rw [Nat.mul_add]
  calc
    _ ≤ 11*2^n*(R370Multi.child q 0).d+11*2^n*(R370Multi.child q 1).d :=
      Nat.add_le_add (square_horizon_tail M n _ (by omega) posM hn)
        (square_horizon_tail M n _ (by omega) posM hn)
    _ ≤ 11*2^n*1+11*2^n*1 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h0') (Nat.mul_le_mul_left _ h1')
    _ = _ := by rw [Nat.pow_succ]; ring

end R370ReturnTail
