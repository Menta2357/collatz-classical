import TerrasClock

namespace MemoryRecord
open TerrasClock (orbit shortcut oddCount orbit_add)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Structural counter so that the kernel can evaluate bit lengths. -/
def digits (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if b=0 then 0 else digits (b/2) n + 1

theorem digits_spec {b n : Nat} (h : b ≤ n) :
    b < 2^(digits b n) ∧ (0<b → 2^(digits b n - 1) ≤ b) := by
  induction n generalizing b with
  | zero =>
    have : b = 0 := by omega
    subst b; decide
  | succ n ih =>
    rw [digits]
    by_cases zero : b = 0
    · subst b; simp
    rw [if_neg zero, Nat.pow_succ, Nat.add_sub_cancel]
    obtain ⟨less,lower⟩ := ih (b:=b/2) (by omega)
    refine ⟨by omega,fun _ => ?_⟩
    by_cases small : b/2 = 0
    · have eq : digits (b/2) n=0 := by rw [small]; cases n <;> simp [digits]
      rw [eq,Nat.pow_zero]; omega
    have low := lower (by omega)
    have pos : 0 < digits (b/2) n := by
      by_cases z : digits (b/2) n = 0
      · rw [z,Nat.pow_zero] at less; omega
      omega
    have eq : 2^(digits (b/2) n) = 2^(digits (b/2) n - 1)*2 := by
      rw [←Nat.pow_succ,show (digits (b/2) n - 1).succ = digits (b/2) n by omega]
    omega

/-- A new record receives eight physical steps per binary digit. -/
def budget (b : Nat) : Nat := 8 * digits b b

/-- Compare with the minimum at entry. Stop at the first new strict minimum.
    There is no oracle for a future contact. -/
def seek (b x : Nat) : Nat → Option Nat
  | 0 => if x < b then some x else none
  | n+1 => if x < b then some x else seek b (shortcut x) n

def finish (i b : Nat) : Prop := b = 1 ∨ (0 < b ∧ 9*(b+1) ≤ 16*i)
instance (i b : Nat) : Decidable (finish i b) := by unfold finish; infer_instance

/-- Only a lower record can replenish the budget. The last argument bounds
    record changes for computation. The initial value b always suffices. -/
def inspectPath (i b : Nat) : Nat → Bool
  | 0 => decide (finish i b)
  | n+1 => if finish i b then true else
      match seek b b (budget b) with
      | none => false
      | some y => inspectPath i y n

theorem seek_hit {b x n y : Nat} (h : seek b x n = some y) :
    y < b ∧ ∃ t ≤ n, orbit x t = y ∧ ∀ j < t, b ≤ orbit x j := by
  induction n generalizing x with
  | zero =>
    simp only [seek] at h
    split at h
    · cases h; exact ⟨by assumption,0,Nat.le_refl _,rfl,by omega⟩
    · contradiction
  | succ n ih =>
    simp only [seek] at h
    split at h
    · cases h; exact ⟨by assumption,0,by omega,rfl,by omega⟩
    · obtain ⟨lt,t,le,e,low⟩ := ih h
      refine ⟨lt,1+t,by omega,?_,?_⟩
      · rw [orbit_add]; exact e
      · intro j hj
        cases j with
        | zero => change b ≤ x; omega
        | succ k =>
          rw [show k+1=1+k by omega,orbit_add]
          exact low k (by omega)

theorem seek_miss {b x n : Nat} (h : seek b x n = none) :
    ∀ j ≤ n, b ≤ orbit x j := by
  induction n generalizing x with
  | zero =>
    simp only [seek] at h
    split at h
    · contradiction
    · intro j hj; have : j = 0 := by omega
      subst j; change b ≤ x; omega
  | succ n ih =>
    simp only [seek] at h
    split at h
    · contradiction
    · intro j hj
      cases j with
      | zero => change b ≤ x; omega
      | succ k =>
        rw [show k+1=1+k by omega,orbit_add]
        exact ih h k (by omega)

theorem hit {i b n : Nat} (h : inspectPath i b n = true) :
    ∃ t, finish i (orbit b t) := by
  induction n generalizing b with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ n ih =>
    by_cases stop : finish i b
    · exact ⟨0,stop⟩
    cases e : seek b b (budget b) with
    | none => simp [inspectPath,stop,e] at h
    | some y =>
      simp only [inspectPath,if_neg stop,e] at h
      obtain ⟨_,u,_,eq,_⟩ := seek_hit e
      obtain ⟨t,ok⟩ := ih h
      exact ⟨u+t,by rw [orbit_add,eq]; exact ok⟩

def Record (v t : Nat) := ∀ j < t, orbit v t < orbit v j

/-- No remaining hidden clock bound on record changes. -/
theorem first_obstruction {i v n : Nat} (le : v ≤ n) (pos : 0 < v)
    (miss : inspectPath i v n = false) :
    ∃ t, Record v t ∧ 0 < orbit v t ∧ ¬finish i (orbit v t) ∧
      ∀ j ≤ budget (orbit v t), orbit v t ≤ orbit (orbit v t) j := by
  have positive : ∀ b k, 0 < b → 0 < orbit b k := by
    intro b k hb
    induction k with
    | zero => exact hb
    | succ k hk =>
      rw [TerrasClock.orbit_succ]
      unfold shortcut
      split <;> omega
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    have ns : ¬finish i v := by
      intro done; simp [inspectPath,done] at miss
    cases e : seek v v (budget v) with
    | none => exact ⟨0,by intro j hj; omega,pos,ns,seek_miss e⟩
    | some y =>
      obtain ⟨ly,u,_,eq,low⟩ := seek_hit e
      simp only [inspectPath,if_neg ns,e] at miss
      obtain ⟨t,recY,py,ny,hy⟩ := ih (v:=y) (by omega) (eq ▸ positive v u pos) miss
      refine ⟨u+t,?_,?_⟩
      · intro j hj
        rw [orbit_add,eq]
        by_cases ju : j < u
        · have atMost : orbit y t ≤ y := by
            cases t with
            | zero => exact Nat.le_refl _
            | succ t => exact Nat.le_of_lt (recY 0 (Nat.zero_lt_succ _))
          exact Nat.lt_of_le_of_lt atMost (Nat.lt_of_lt_of_le ly (low j ju))
        · have je : j=u+(j-u) := by omega
          rw [je,orbit_add,eq]
          exact recY (j-u) (by omega)
      · rw [orbit_add,eq]; exact ⟨py,ny,hy⟩

end MemoryRecord
