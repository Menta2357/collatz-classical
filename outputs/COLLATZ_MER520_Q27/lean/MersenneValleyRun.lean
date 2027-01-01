import MersenneRankedRun
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MersenneValleyRun
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)
open MersenneRankedRun (Run Ordered global_cap)
set_option maxHeartbeats 1500000

/-- Two odd steps and one even step between successive local minima. -/
theorem triple {x z : Nat} (eq : x+5=8*z) :
    x%2=1 ∧ shortcut x%2=1 ∧ shortcut (shortcut x)%2=0 ∧
    x < shortcut x ∧ shortcut x < shortcut (shortcut x) ∧
    orbit x 3+5=9*z ∧ x < orbit x 3 := by
  have a := shortcut_odd (x:=x) (by omega)
  have b := shortcut_odd (x:=shortcut x) (by omega)
  have c := shortcut_even (x:=shortcut (shortcut x)) (by omega)
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ shortcut (shortcut (shortcut x))+5=9*z ∧
    x < shortcut (shortcut (shortcut x))
  omega

/-- A lower envelope for the whole run and a quantitative height at its end. -/
theorem rise {N x u : Nat} (eq : x+5=8^N*u) :
    (∀ t ≤ 3*N, x ≤ orbit x t) ∧
    orbit x (3*N)+5=9^N*u ∧
    (8+N)*(x+5) ≤ 8*(orbit x (3*N)+5) := by
  induction N generalizing x u with
  | zero =>
    simp [orbit] at eq ⊢
    exact eq
  | succ N ih =>
    have inp : x+5=8*(8^N*u) := by rw [eq,pow_succ]; ring
    obtain ⟨_,_,_,a,b,step,grow⟩ := triple inp
    have again : orbit x 3+5=8^N*(9*u) := by rw [step]; ring
    obtain ⟨low,last,price⟩ := ih again
    have split : 3*(N+1)=3+3*N := by omega
    refine ⟨?_,?_,?_⟩
    · intro t ht
      by_cases early : t<3
      · have cases : t=0 ∨ t=1 ∨ t=2 := by omega
        rcases cases with rfl | rfl | rfl
        · exact Nat.le_refl _
        · exact a.le
        · exact (a.trans b).le
      · have late := low (t-3) (by omega)
        rw [←orbit_add,Nat.add_sub_of_le (by omega : 3 ≤ t)] at late
        exact grow.le.trans late
    · rw [split,orbit_add,last,pow_succ]
      ring
    · rw [split,orbit_add]
      have inc : x+5 ≤ 8*(orbit x 3-x) := by omega
      have pay := Nat.mul_le_mul_left N grow.le
      have sub : orbit x 3-x+x=orbit x 3 := Nat.sub_add_cancel grow.le
      nlinarith only [price,inc,pay,sub]

theorem large_peak {x u C : Nat} (cp : 0<C) (eq : x+5=8^(8*C)*u) :
    C*x < orbit x (3*(8*C)) := by
  have pay := (rise eq).2.2
  nlinarith only [pay,cp,Nat.zero_le x]

theorem scale (m : Nat) : (m+2)*2^m ≤ 2*3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (m*2^m)]

theorem above_sources {m V A p : Nat} (cut : 8*A ≤ m)
    (value : 8*V+1=3^(m+2)) (small : p+1 < 3*2^m) : A*p < V := by
  have lower := scale m
  have factor := Nat.mul_le_mul_right (2^m) cut
  have upper := Nat.mul_le_mul_left A small
  have power := Nat.one_le_pow m 2 (by decide)
  rw [pow_succ,pow_succ] at value
  nlinarith only [lower,factor,upper,power,value,Nat.zero_le A,Nat.zero_le (A*2^m)]

/-- A ranked route on the Y side either stops before the prescribed valley
    or must swallow it inside a jump that exceeds the multiplier. -/
theorem high_contact {q B A m V u p d k : Nat} {rank : Fin q → Nat → Nat}
    {c : Fin q} {watch : Nat → Prop} (ord : Ordered rank) (b : 1 ≤ B)
    (cut : 8*A ≤ m) (value : 8*V+1=3^(m+2)) (small : p+1 < 3*2^m)
    (eq : V+5=8^(8*B^q)*u) (obs : watch (orbit V (3*(8*B^q))))
    (run : Run rank B watch c V d) (hit : orbit p k=orbit V d) :
    d < 3*(8*B^q) ∧ A*p < orbit p k := by
  have early : d < 3*(8*B^q) := by
    by_contra later
    have bound := global_cap ord b run (3*(8*B^q)) (by omega) (Or.inr obs)
    exact Nat.not_lt_of_ge bound (large_peak (Nat.pow_pos b) eq)
  have low := (rise eq).1 d early.le
  rw [hit]
  exact ⟨early,(above_sources cut value small).trans_le low⟩

end MersenneValleyRun
