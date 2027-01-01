import Mer476
namespace Mer477
open TerrasClock Mer422 Mer474 Mer475

def reps (n : Nat) := (List.range n).flatMap fun q =>
  (List.range (3^q)).map (fun r => 3^q+r)

theorem support (k w : Nat) (nz : fiber k w ≠ 0) : w ∈ reps (k+1) := by
  have pres : ((List.range (2^k)).filter (fun j => decide (orbit (2^k+j) k=w))) ≠ [] := by
    intro eq
    apply nz
    unfold fiber count
    rw [eq]
    rfl
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ pres
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hj
  have hj' := List.mem_range.mp mem
  let x := 2^k+j
  have hi : x < 2^(k+1) := by unfold x; rw [Nat.pow_succ]; omega
  have lo := (locate (Nat.le_add_right _ _) hi).1
  have top := Mer476.upper k 2 x (by unfold x; omega)
  have eq : orbit x k=w := of_decide_eq_true hit
  rw [eq] at lo top
  have le (y n : Nat) : oddCount y n ≤ n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [oddCount]; split <;> omega
  apply List.mem_flatMap.mpr
  refine ⟨oddCount x k,List.mem_range.mpr (Nat.lt_succ_of_le (le x k)),?_⟩
  exact List.mem_map.mpr ⟨w-3^oddCount x k,List.mem_range.mpr (by omega),Nat.add_sub_of_le lo⟩

theorem appendSum (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

theorem permSum {a b : List Nat} (p : a.Perm b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

theorem packed (k n : Nat) : ((reps n).map (term k)).sum =
    total n (fun q => total (3^q) (pair k q)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : ((List.range (3^n)).map (fun r => 3^n+r)).map (term k) =
        (List.range (3^n)).map (pair k n) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      simp [pair,term,Mer476.empty k n r (List.mem_range.mp hr)]
    rw [Mer422.succ,← ih]
    unfold reps
    rw [List.range_succ,List.flatMap_append,List.map_append,appendSum]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,eq]
    rfl

theorem subset (f : Nat → Nat) (F S : List Nat) (nd : F.Nodup)
    (sub : ∀ w ∈ F, f w ≠ 0 → w ∈ S) :
    (F.map f).sum ≤ (S.map f).sum := by
  induction F generalizing S with
  | nil => simp
  | cons w F ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases zero : f w=0
    · rw [zero,Nat.zero_add]
      exact ih S tail (fun y hy => sub y (by simp [hy]))
    have p := List.perm_cons_erase (sub w (by simp) zero)
    rw [permSum (p.map f),List.map_cons,List.sum_cons]
    apply Nat.add_le_add_left
    apply ih _ tail
    intro y hy nz
    have ne : y≠w := by intro e; subst y; contradiction
    have mem := p.mem_iff.mp (sub y (by simp [hy]) nz)
    exact (List.mem_cons.mp mem).resolve_left ne

theorem energy (k : Nat) (F : List Nat) (nd : F.Nodup) :
    (F.map (term k)).sum ≤ G k := by
  unfold G
  rw [← packed]
  apply subset _ _ _ nd
  intro w _ nz
  apply support
  intro zero
  exact nz (by simp [term,zero])

theorem cross (x : Nat) (ys : List Nat) :
    2*x*ys.sum ≤ ys.length*x^2 + (ys.map (fun y => y^2)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have h := (Mer475.squares x y).2
    rw [Nat.pow_two (x+y),Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x,
      ← Nat.pow_two x,← Nat.pow_two y] at h
    rw [List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul ys.length,List.map_cons,List.sum_cons,
      Nat.mul_assoc 2 x y]
    omega

theorem cauchy (xs : List Nat) :
    xs.sum^2 ≤ xs.length*(xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := cross x xs
    rw [Nat.mul_assoc] at h
    rw [List.sum_cons,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,
      Nat.mul_add xs.length,Nat.pow_two (x+xs.sum),Nat.add_mul,Nat.mul_add,Nat.mul_add,
      Nat.mul_comm xs.sum x,← Nat.pow_two x,← Nat.pow_two xs.sum]
    omega

def mass (k : Nat) (F : List Nat) := (F.map (fiber k)).sum

theorem bound (k R : Nat) (F : List Nat) (nd : F.Nodup) (lo : ∀ w ∈ F, R≤w) :
    R*(mass k F)^2 ≤ F.length*G k ∧ F.length*G k ≤ 2*F.length*E k := by
  have scale (L : List Nat) (h : ∀ w ∈ L, R≤w) :
      R*((L.map (fiber k)).map (fun x => x^2)).sum ≤ (L.map (term k)).sum := by
    induction L with
    | nil => simp
    | cons w L ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (h w (by simp))) (ih (fun y hy => h y (by simp [hy])))
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (cauchy (F.map (fiber k))))
    rw [List.length_map,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (scale F lo) (energy k F nd))
  · rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Mer476.compare k).2

def countHit (k : Nat) (F : List Nat) :=
  count (2^k) (fun j => decide (orbit (2^k+j) k ∈ F))

theorem hits (k : Nat) (F : List Nat) (nd : F.Nodup) : countHit k F = mass k F := by
  induction F with
  | nil => simp [mass,countHit,count]
  | cons w F ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [show mass k (w::F)=fiber k w+mass k F by simp [mass],← ih tail]
    unfold countHit fiber
    rw [asTotal,asTotal,asTotal]
    generalize 2^k=N
    -- Keep the start fixed while extending the length.
    suffices aux : ∀ M, total M (fun j => if decide (orbit (N+j) k ∈ w::F) then 1 else 0) =
        total M (fun j => if decide (orbit (N+j) k=w) then 1 else 0) +
        total M (fun j => if decide (orbit (N+j) k ∈ F) then 1 else 0) from aux N
    intro M
    induction M with
    | zero => rfl
    | succ M prev =>
      rw [Mer422.succ,Mer422.succ,Mer422.succ,prev]
      by_cases h : orbit (N+M) k=w
      · simp only [decide_eq_true_eq,List.mem_cons,h,no,or_false,if_true,if_false]
        omega
      · simp only [decide_eq_true_eq,List.mem_cons,h,false_or,if_false]
        omega

end Mer477
