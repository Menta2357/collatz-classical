import Component159
namespace Near163
open Component159
def iter (b : Nat) : Nat → Nat
 | 0 => b
 | n+1 => T (iter b n)
theorem away (x : Nat) (h : x%3≠0) : T x%3≠0 := by
  unfold T;split <;> omega
theorem later (b k : Nat) (h : b%4=3) : iter b (k+1)%3≠0 := by
  induction k with
  | zero => change T b%3≠0; unfold T; split <;> omega
  | succ k ih => exact away _ ih
theorem tight (A : Nat → Prop) (b x : Nat) (large : 4<b)
    (least : ∀ n, 0<n → A n → b≤n) (step : ∀ n, A n ↔ A (T n))
    (h : A x) (near : 1000000*x≤1000001*b) (lo : b≤x) (unit : x%3≠0) :
    x%36=7 ∨ x%36=19 := by
  have odd : x%2=1 := by
    apply Classical.byContradiction; intro bad
    have d := (step x).mp h
    rw [show T x=x/2 by unfold T;rw [if_neg bad]] at d
    have := least _ (by omega) d
    omega
  have four : x%4=3 := by
    apply Classical.byContradiction; intro bad
    have a := (step (T x)).mp ((step x).mp h)
    rw [show T (T x)=(3*x+1)/4 by unfold T;split <;> split <;> omega] at a
    have := least _ (by omega) a
    omega
  have three : x%3≠2 := by
    intro bad
    have a : A ((2*x-1)/3) := by
      rw [step,show T ((2*x-1)/3)=x by unfold T;split <;> omega];exact h
    have := least _ (by omega) a
    omega
  have nine : x%9≠4 := by
    intro bad
    have a : A ((8*x-5)/9) := by
      rw [step,show T ((8*x-5)/9)=(4*x-1)/3 by unfold T;split <;> omega,
          step,show T ((4*x-1)/3)=2*x by unfold T;split <;> omega,
          step,show T (2*x)=x by unfold T;split <;> omega]
      exact h
    have := least _ (by omega) a
    omega
  have e : x%36%4=3 ∧ x%36%3≠2 ∧ x%36%3≠0 ∧ x%36%9≠4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 36),Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 36),Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 36)]
    exact ⟨four,three,unit,nine⟩
  have test : ∀ r : Nat, r<36 → r%4=3 ∧ r%3≠2 ∧ r%3≠0 ∧ r%9≠4 → r=7 ∨ r=19 := by decide
  exact test _ (Nat.mod_lt _ (by decide)) e
end Near163
