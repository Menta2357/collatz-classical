import Mer316
import Mer317

noncomputable section
namespace Mer318
open Mer315 Mer316 Mer317
set_option maxHeartbeats 1200000

def mu : ℝ := 127/128
def base (L : Nat) : ℝ := L + 2^28*(1-mu^L)
def corr (L : Nat) (C : Int) : ℝ := 4*lam^(L-1)*R L C
def V (L : Nat) (C : Int) : ℝ := W L C + (base L + corr L C)

theorem lamPos : 0 < lam := by norm_num [lam]
theorem lamSmall : lam ≤ 1 := by norm_num [lam]

theorem budget (n : Nat) :
    (4096+16*(n:ℝ))*lam^n ≤ 8192*mu^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0≤mu by norm_num [mu])
    have e : (4096+16*((n:ℝ)+1))*lam ≤ (4096+16*(n:ℝ))*mu := by
      unfold lam mu
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have f := mul_le_mul_of_nonneg_right e (pow_nonneg lamPos.le n)
    linarith only [h,f]

theorem concavity (n : Nat) :
    (base n + base (n+2))/2 + 8192*mu^n = base (n+1) := by
  unfold base
  rw [pow_add,pow_succ]
  push_cast
  unfold mu
  ring

theorem corrNonneg (L : Nat) (C : Int) : 0 ≤ corr L C := by
  unfold corr lam
  positivity

theorem corrBound (n L : Nat) (C : Int) (lo : n≤L) (hi : L≤n+2) :
    corr L C ≤ 16*((n:ℝ)+2)*lam^n := by
  have P : lam^(L-1) ≤ 2*lam^n := by
    have H := pow_le_pow_of_le_one lamPos.le lamSmall (show n≤L-1+1 by omega)
    rw [pow_succ] at H
    have K := pow_nonneg lamPos.le (L-1)
    unfold lam at *
    linarith only [H,K]
  have Q : (R L C:ℝ) ≤ 2*((n:ℝ)+2) := by
    exact_mod_cast (show R L C ≤ 2*(n+2) by have h := (bounds L C).2; omega)
  have S := mul_le_mul P Q (Nat.cast_nonneg _) (by unfold lam; positivity)
  unfold corr
  linarith only [S]

theorem oddBudget (n : Nat) (A B : Int) :
    (base n + corr n A + (base (n+2) + corr (n+2) B))/2 +
      2*lam^n ≤ base (n+1) := by
  have a := corrBound n n A le_rfl (by omega)
  have b := corrBound n (n+2) B (by omega) le_rfl
  linarith only [a,b,budget n,concavity n,pow_nonneg lamPos.le n]

def childExtra (H M L p b : Nat) : ℝ :=
  let u := bit H (p+L) b
  let v := bit M p b
  let A := next H (p+L) b
  let B := next M p b
  if v ≤ L+u then base (L+u-v) + corr (L+u-v) (gap A B (L+u-v))
  else base 1 + corr 1 (gap B A 1)

def childV (H M L p b : Nat) := childW H M L p b + childExtra H M L p b

theorem oriented (H M L p b : Nat) :
    childV H M L p b =
      if bit M p b ≤ L + bit H (p+L) b then
        V (L+bit H (p+L) b-bit M p b)
          (gap (next H (p+L) b) (next M p b) (L+bit H (p+L) b-bit M p b))
      else V 1 (gap (next M p b) (next H (p+L) b) 1) := by
  unfold childV childW childExtra
  dsimp only
  split <;> rfl

theorem regularExtra (H M n p b : Nat) :
    childExtra H M (n+1) p b =
      let l := n+1+bit H (p+(n+1)) b-bit M p b
      base l + corr l (gap (next H (p+(n+1)) b) (next M p b) l) := by
  have v : bit M p b < 2 := Nat.mod_lt _ (by decide)
  unfold childExtra
  dsimp only
  rw [if_pos (by omega : bit M p b ≤ n+1+bit H (p+(n+1)) b)]

theorem pairBits (H M L p b : Nat) (hb : b<2) :
    ((bit H (p+L) b:Int)-bit M p b)%2 = gap H M L%2 := by
  have U : bit H (p+L) b < 2 := Nat.mod_lt _ (by decide)
  have Vb : bit M p b < 2 := Nat.mod_lt _ (by decide)
  apply (fair H M L p _ _ U Vb).mp
  refine ⟨b,⟨hb,rfl,rfl⟩,?_⟩
  rintro j ⟨hj,_,hv⟩
  simp only [parity] at hv
  omega

theorem extraMean (H M n p : Nat) :
    (childExtra H M (n+1) p 0 + childExtra H M (n+1) p 1)/2 +
      2*lam^n ≤ base (n+1) + corr (n+1) (gap H M (n+1)) := by
  rw [regularExtra,regularExtra]
  dsimp only
  by_cases even : gap H M (n+1)%2=0
  · have a := (physicalBook H M (n+1) p 0 (by decide) even).1
    have b := (physicalBook H M (n+1) p 1 (by decide) even).1
    rw [a,b,Nat.add_sub_cancel,Nat.add_sub_cancel]
    have h := physicalDescent H M (n+1) p (by omega) even
    have r : (R (n+1) (childGap H M (n+1) p 0):ℝ) +
        R (n+1) (childGap H M (n+1) p 1) + 1 ≤ 2*(R (n+1) (gap H M (n+1)):ℝ) := by
      exact_mod_cast h
    unfold childGap at r
    simp only [corr,Nat.add_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_left r (pow_nonneg lamPos.le n)]
  · have a := pairBits H M (n+1) p 0 (by decide)
    have b := pairBits H M (n+1) p 1 (by decide)
    have u : bit H (p+(n+1)) 0 < 2 := Nat.mod_lt _ (by decide)
    have v : bit H (p+(n+1)) 1 < 2 := Nat.mod_lt _ (by decide)
    apply le_trans _ (le_add_of_nonneg_right (corrNonneg _ _))
    rcases halves M p with ⟨f,g⟩|⟨f,g⟩
    · rw [show n+1+bit H (p+(n+1)) 0-bit M p 0=n+2 by omega,
          show n+1+bit H (p+(n+1)) 1-bit M p 1=n by omega,
          add_comm (base (n+2) + _)]
      exact oddBudget n _ _
    · rw [show n+1+bit H (p+(n+1)) 0-bit M p 0=n by omega,
          show n+1+bit H (p+(n+1)) 1-bit M p 1=n+2 by omega]
      exact oddBudget n _ _

theorem positiveLevel (H M n p : Nat) :
    (childV H M (n+1) p 0 + childV H M (n+1) p 1)/2 +
      lam^n + W (n+1) (gap H M (n+1))/63 ≤ V (n+1) (gap H M (n+1)) := by
  have w := mean H M (n+1) p
  rw [Nat.add_sub_cancel] at w
  unfold childV V
  linarith only [w,extraMean H M n p]

theorem lowExtra (L : Nat) (C : Int) (h : L≤1) :
    base L + corr L C ≤ 2097161 := by
  have r : (R L C:ℝ) ≤ 2 := by
    exact_mod_cast (show R L C ≤ 2 by have u := (bounds L C).2; omega)
  rcases (show L=0 ∨ L=1 by omega) with e|e <;> subst L <;>
    norm_num [base,mu,corr] <;> linarith

theorem tieExtra (H M p b : Nat) : childExtra H M 0 p b ≤ 2097161 := by
  have u : bit H (p+0) b < 2 := Nat.mod_lt _ (by decide)
  unfold childExtra
  dsimp only
  split <;> apply lowExtra <;> omega

theorem zeroLevel (H M p : Nat) :
    (childV H M 0 p 0 + childV H M 0 p 1)/2 +
      W 0 (gap H M 0)/63 ≤ V 0 (gap H M 0) + 2097162 := by
  have B : base 0 = 0 := by norm_num [base]
  unfold childV V
  rw [B]
  linarith only [tie H M p,tieExtra H M p 0,tieExtra H M p 1,corrNonneg 0 (gap H M 0)]

def Outside (L : Nat) (C : Int) : Prop := L ≠ 0 ∨ 132121269 ≤ W L C

theorem drift (H M L p : Nat) (out : Outside L (gap H M L)) :
    (childV H M L p 0 + childV H M L p 1)/2 + lam^(L-1) ≤ V L (gap H M L) := by
  cases L with
  | zero =>
    have h := out.resolve_left (by simp)
    rw [show 0-1=0 by decide,pow_zero]
    linarith only [h,zeroLevel H M p]
  | succ n =>
    rw [Nat.succ_sub_one]
    have w : 0 ≤ W (n+1) (gap H M (n+1)) := by unfold W lam; positivity
    linarith only [w,positiveLevel H M n p]

theorem uniform (N : Nat) : ∃ ε : ℝ, 0<ε ∧ ∀ H M L p : Nat, L≤N →
    Outside L (gap H M L) →
    (childV H M L p 0 + childV H M L p 1)/2 + ε ≤ V L (gap H M L) := by
  refine ⟨lam^N,pow_pos lamPos N,?_⟩
  intro H M L p le out
  have h := pow_le_pow_of_le_one lamPos.le lamSmall (show L-1≤N by omega)
  exact le_trans (add_le_add le_rfl h) (drift H M L p out)

theorem exceptionalBox (L : Nat) (C : Int) (h : ¬Outside L C) :
    L=0 ∧ |C| < (132121269:Int)^2 := by
  have z : L=0 := by by_contra e; exact h (.inl e)
  subst L
  have w : W 0 C < 132121269 := lt_of_not_ge (fun e => h (.inr e))
  simp only [W,E,pow_zero,one_mul,div_one] at w
  have a : |(C:ℝ)| < (132121269:ℝ)^2 := by
    nlinarith only [Real.sq_sqrt (abs_nonneg (C:ℝ)),Real.sqrt_nonneg |(C:ℝ)|,w]
  exact ⟨rfl,by exact_mod_cast a⟩

theorem strictDrift (H M L p : Nat) (out : Outside L (gap H M L)) :
    (childV H M L p 0 + childV H M L p 1)/2 < V L (gap H M L) := by
  linarith only [drift H M L p out,pow_pos lamPos (L-1)]

end Mer318
