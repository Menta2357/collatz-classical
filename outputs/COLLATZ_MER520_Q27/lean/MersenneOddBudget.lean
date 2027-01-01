import MersenneFirstGate
import MersenneGreedyInverse

namespace MersenneOddBudget
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd oddCount oddCount_add)
open MersenneFirstGate (Paid Source)
set_option maxHeartbeats 1500000

theorem anchor {i m : Nat} (entry : 9*i+7=2^m) :
    orbit (Y i) m+1=3^(m+1) := by
  rw [MersenneGreedyInverse.anchor entry]
  simp only [MersenneGreedyInverse.stem,Nat.sub_zero,pow_zero,one_mul]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

/-- Multiplication on the shifted coordinate is exact at odd steps. The even
    correction depends on its position, bounded here by moving all evens first. -/
theorem bounds (x k : Nat) :
    ∃ e, k=oddCount x k+e ∧
      3^oddCount x k*(x+1) ≤ 2^k*(orbit x k+1) ∧
      2^k*(orbit x k+1) ≤ 3^oddCount x k*(x+2^e) := by
  induction k with
  | zero => exact ⟨0,by simp [oddCount,orbit]⟩
  | succ k ih =>
    obtain ⟨e,ke,lo,hi⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (orbit x k) with even | odd
    · have h := shortcut_even even
      have c : oddCount x (k+1)=oddCount x k := by simp [oddCount,even]
      have eq : 2^(k+1)*(orbit x (k+1)+1) = 2^k*(orbit x k+1)+2^k := by
        rw [TerrasClock.orbit_succ,pow_succ]
        nlinarith only [congrArg (fun t => 2^k*t) h]
      have price : 2^k ≤ 3^oddCount x k * 2^e := by
        calc
          _ = 2^oddCount x k * 2^e := by rw [←pow_add,←ke]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      refine ⟨e+1,by omega,?_⟩
      rw [c,eq,pow_succ (2:Nat) e]
      exact ⟨lo.trans (Nat.le_add_right _ _),by nlinarith only [hi,price]⟩
    · have h := shortcut_odd odd
      have c : oddCount x (k+1)=oddCount x k+1 := by simp [oddCount,odd]
      have eq : 2^(k+1)*(orbit x (k+1)+1) = 3*(2^k*(orbit x k+1)) := by
        rw [TerrasClock.orbit_succ,pow_succ]
        nlinarith only [congrArg (fun t => 2^k*t) h]
      refine ⟨e,by omega,?_⟩
      rw [c,eq,pow_succ (3:Nat) (oddCount x k)]
      constructor <;> nlinarith only [lo,hi]

theorem source_bound {i m p : Nat} (entry : 9*i+7=2^m) (src : Source i p) :
    0 < p ∧ p+1 < 3*2^m := by
  rcases src with ⟨pos,price⟩ | ⟨j,lt,rfl | rfl⟩
  · omega
  · unfold X
    omega
  · unfold Y
    omega

/-- At most one extra even step per odd step is affordable in any word reaching
    an endpoint at least as large as the positive source. -/
theorem clock_bound {p k : Nat} (pos : 0 < p) (large : p ≤ orbit p k) :
    k ≤ 2*oddCount p k := by
  have growth : 2^k * orbit p k ≤ 2^(2*oddCount p k) * p := by
    clear large
    induction k with
    | zero => simp [oddCount,orbit]
    | succ k ih =>
      have step : 2^(k+1) * orbit p (k+1) = 2^k*(2*shortcut (orbit p k)) := by
        rw [TerrasClock.orbit_succ,pow_succ,mul_assoc]
      rw [step]
      rcases Nat.mod_two_eq_zero_or_one (orbit p k) with even | odd
      · rw [shortcut_even even]
        simpa [oddCount,even] using ih
      · have grow : 2*shortcut (orbit p k) ≤ 4*orbit p k := by
          have h := shortcut_odd odd
          omega
        rw [show oddCount p (k+1)=oddCount p k+1 by simp [oddCount,odd],mul_add,
            mul_one,pow_add]
        have pay := Nat.mul_le_mul_left (2^k) grow
        norm_num
        nlinarith only [pay,ih]
  have h := (Nat.mul_le_mul_left (2^k) large).trans growth
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp
    (Nat.le_of_mul_le_mul_right h pos)

/-- H≤m would force the starting value to be at least Y(i). -/
theorem many_odd {i m p k : Nat} (entry : 9*i+7=2^m) (src : Source i p)
    (meet : orbit p k=orbit (Y i) m) : m+1 ≤ oddCount p k := by
  obtain ⟨_,small⟩ := source_bound entry src
  obtain ⟨e,ke,_,hi⟩ := bounds p k
  rw [meet,anchor entry] at hi
  by_contra ht
  let h := oddCount p k
  have hm : h ≤ m := by dsimp [h]; omega
  have eq : (3:Nat)^(m+1)=3^h*(3*3^(m-h)) := by
    rw [←pow_succ',←pow_add,show h+(m-h+1)=m+1 by omega]
  have low : 3*2^m*2^e ≤ p+2^e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(3:Nat)^h by positivity)
    calc
      _ = 2^k * (3^h*(3*2^(m-h))) := by
        have pow : (2:Nat)^m=2^h*2^(m-h) := by rw [←pow_add,Nat.add_sub_of_le hm]
        rw [pow,ke,pow_add]
        dsimp [h]
        ring
      _ ≤ 2^k * 3^(m+1) := by
        rw [eq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by decide) _)))
      _ ≤ _ := hi
  have pay := Nat.mul_le_mul_right (2^e) small
  have pos := Nat.one_le_pow e 2 (by decide)
  have pay' := Nat.mul_le_mul_left p pos
  nlinarith

/-- Split at the first time with exactly r odd steps. -/
theorem split_prefix {p k r : Nat} (le : r ≤ oddCount p k) :
    ∃ l ≤ k, oddCount p l=r := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp [oddCount] at le ⊢; omega⟩
  | succ k ih =>
    by_cases h : r ≤ oddCount p k
    · obtain ⟨l,hl,e⟩ := ih h
      exact ⟨l,by omega,e⟩
    · refine ⟨k+1,le_rfl,?_⟩
      simp only [oddCount] at le ⊢
      by_cases odd : orbit p k%2=1 <;> simp only [odd, if_true, if_false] at le ⊢ <;> omega

/-- Translate a physical path backwards by an integral multiple of 3^r at
    the target. Strict positivity of the translated target is essential. -/
theorem translate {p k q n : Nat} (pos : 0<n)
    (eq : orbit p k=n+3^oddCount p k*q) :
    ∃ x, 0<x ∧ p=x+2^k*q ∧ orbit x k=n ∧ oddCount x k=oddCount p k := by
  induction k generalizing n q with
  | zero =>
    simp [orbit,oddCount] at eq
    exact ⟨n,pos,by simpa [orbit,oddCount] using eq⟩
  | succ k ih =>
    rw [TerrasClock.orbit_succ] at eq
    obtain ⟨u,up,shift,f,parity⟩ : ∃ u, 0<u ∧
        orbit p k=u+3^oddCount p k*(2*q) ∧ shortcut u=n ∧ u%2=orbit p k%2 := by
      rcases Nat.mod_two_eq_zero_or_one (orbit p k) with even | odd
      · have h := shortcut_even even
        rw [show oddCount p (k+1)=oddCount p k by simp [oddCount,even]] at eq
        have e := shortcut_even (x:=2*n) (by omega)
        refine ⟨2*n,by omega,?_,by omega,by omega⟩
        rw [show 3^oddCount p k*(2*q)=2*(3^oddCount p k*q) by ring]
        omega
      · have h := shortcut_odd odd
        rw [show oddCount p (k+1)=oddCount p k+1 by simp [oddCount,odd],
          pow_succ,show 3^oddCount p k*3*q=3*(3^oddCount p k*q) by ring] at eq
        let u := orbit p k-2*(3^oddCount p k*q)
        have rel : 3*u+1=2*n := by dsimp [u]; omega
        have e := shortcut_odd (x:=u) (by omega)
        refine ⟨u,by omega,?_,by omega,by omega⟩
        rw [show 3^oddCount p k*(2*q)=2*(3^oddCount p k*q) by ring]
        omega
    obtain ⟨x,xp,hx,reached,cnt⟩ := ih up shift
    refine ⟨x,xp,?_,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact hx
    · rw [TerrasClock.orbit_succ,reached,f]
    · simp only [oddCount,cnt,reached,parity]

end MersenneOddBudget
