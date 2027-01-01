import Std
namespace Component159
def T (n : Nat) := if n%2=1 then (3*n+1)/2 else n/2
theorem window (A : Nat → Prop) (i b : Nat)
    (start : A (27*i+20)) (mem : A b) (pos : 1<b)
    (least : ∀ n, 0<n → A n → b≤n)
    (step : ∀ n, A n ↔ A (T n)) :
    b≤16*i+11 ∧ b%4=3 ∧ b%3≠2 ∧ b%9≠4 := by
  have up : b≤16*i+11 := by
    apply least _ (by omega)
    rw [step,show T (16*i+11)=24*i+17 by unfold T;split <;> omega,
        step,show T (24*i+17)=36*i+26 by unfold T;split <;> omega,
        step,show T (36*i+26)=18*i+13 by unfold T;split <;> omega,
        step,show T (18*i+13)=27*i+20 by unfold T;split <;> omega]
    exact start
  have odd : b%2=1 := by
    apply Classical.byContradiction; intro h
    have a := (step b).mp mem
    rw [show T b=b/2 by unfold T;rw [if_neg h]] at a
    have := least _ (by omega) a
    omega
  refine ⟨up,?_,?_,?_⟩
  · apply Classical.byContradiction; intro h
    have a := (step (T b)).mp ((step b).mp mem)
    rw [show T (T b)=(3*b+1)/4 by unfold T;split <;> split <;> omega] at a
    have := least _ (by omega) a
    omega
  · intro h
    have e : T ((2*b-1)/3)=b := by unfold T;split <;> omega
    have := least ((2*b-1)/3) (by omega) ((step _).mpr (e.symm ▸ mem : A (T ((2*b-1)/3))))
    omega
  · intro h
    have a : A ((8*b-5)/9) := by
      rw [step,show T ((8*b-5)/9)=(4*b-1)/3 by unfold T;split <;> omega,
          step,show T ((4*b-1)/3)=2*b by unfold T;split <;> omega,
          step,show T (2*b)=b by unfold T;split <;> omega]
      exact mem
    have := least _ (by omega) a
    omega
end Component159
