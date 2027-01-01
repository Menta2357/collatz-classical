import Mer321
import Mathlib.Topology.Order.MonotoneConvergence

namespace Mer322
open Mer319 Filter
open scoped Topology

-- Count binary words, with multiplicity even when both children agree.
def count : Nat → State → Nat
  | 0, s => if s=(0,0) then 0 else 1
  | n+1, s => count n (step s 0) + count n (step s 1)

noncomputable def S (n : Nat) (s : State) : ℝ := (count n s:ℝ)/2^n

theorem count_zero (s : State) : count 0 s = if s=(0,0) then 0 else 1 := rfl
theorem count_succ (n : Nat) (s : State) :
    count (n+1) s = count n (step s 0) + count n (step s 1) := rfl

theorem count_absorbed (n : Nat) : count n (0,0) = 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp only [count_succ,Mer320.absorbing,ih,Nat.add_zero]

theorem count_le (n : Nat) (s : State) : count n s ≤ 2^n := by
  induction n generalizing s with
  | zero => rw [count_zero]; split <;> simp
  | succ n ih =>
    rw [count_succ,pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

theorem absorbed (n : Nat) : S n (0,0)=0 := by simp [S,count_absorbed]

theorem bounds (n : Nat) (s : State) : 0 ≤ S n s ∧ S n s ≤ 1 := by
  unfold S
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast count_le n s

theorem mean (n : Nat) (s : State) :
    S (n+1) s = (S n (step s 0)+S n (step s 1))/2 := by
  unfold S
  rw [count_succ,Nat.cast_add,pow_succ,←add_div]
  ring

theorem decreasing (n : Nat) (s : State) : S (n+1) s ≤ S n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : s=(0,0)
    · subst s; simp only [absorbed,le_refl]
    · have e : S 0 s=1 := by simp [S,count_zero,h]
      rw [e]
      exact (bounds 1 s).2
  | succ n ih =>
    rw [mean (n+1),mean n s]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem antitone (s : State) : Antitone (fun n => S n s) :=
  antitone_nat_of_succ_le (fun n => decreasing n s)

noncomputable def survival (s : State) : ℝ := ⨅ n : Nat, S n s

theorem tendsto_survival (s : State) :
    Tendsto (fun n => S n s) atTop (𝓝 (survival s)) := by
  apply tendsto_atTop_ciInf (antitone s)
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (bounds n s).1

theorem survival_bounds (s : State) : 0 ≤ survival s ∧ survival s ≤ 1 :=
  ⟨ge_of_tendsto (tendsto_survival s) (Eventually.of_forall fun n => (bounds n s).1),
   le_of_tendsto (tendsto_survival s) (Eventually.of_forall fun n => (bounds n s).2)⟩

theorem survival_origin : survival (0,0)=0 :=
  tendsto_nhds_unique (tendsto_survival (0,0)) (by simp only [absorbed]; exact tendsto_const_nhds)

theorem harmonic (s : State) :
    survival s = (survival (step s 0)+survival (step s 1))/2 := by
  have shift : Tendsto (fun n => S (n+1) s) atTop (𝓝 (survival s)) :=
    (tendsto_survival s).comp (tendsto_add_atTop_nat 1)
  simp only [mean] at shift
  exact tendsto_nhds_unique shift
    (((tendsto_survival (step s 0)).add (tendsto_survival (step s 1))).div_const 2)

theorem survival_zero (s : State) : survival s=0 :=
  Mer321.maximumPrinciple survival (fun t => (survival_bounds t).1)
    (fun t => (survival_bounds t).2) survival_origin (fun t => (harmonic t).le) s

theorem tendsto_zero (s : State) : Tendsto (fun n => S n s) atTop (𝓝 0) := by
  simpa only [survival_zero] using tendsto_survival s

end Mer322
