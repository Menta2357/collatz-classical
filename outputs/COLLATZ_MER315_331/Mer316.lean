import Mer315
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Mer316
open Mer315
set_option maxHeartbeats 800000

def lam : ℝ := 63/64
def E (L : Nat) (C : Int) : ℝ := C / (3:ℝ)^L
def W (L : Nat) (C : Int) := lam^L * Real.sqrt |E L C|
def rate (v : Nat) : ℝ := if v=0 then 708/1000 else 1225/1000

theorem normalized {L l u v : Nat} {C D : Int}
    (level : L+u=l+v) (book : 2*D=3^u*C+(u:Int)-3^l*(v:Int)) :
    2*E l D = 3^v*E L C + (u:ℝ)/3^l - v := by
  have B := congrArg (fun z : Int => (z:ℝ)) book
  push_cast at B
  have P : (3:ℝ)^L*3^u=3^l*3^v := by rw [←pow_add,←pow_add,level]
  unfold E
  field_simp
  linear_combination (3:ℝ)^l * 3^L * B + 3^l * (C:ℝ) * P

private theorem rootBound (x y a b : ℝ) (ha : 0≤a) (hb : b≤2*a^2)
    (bp : 0≤b) (h : |2*y-b*x|≤1) :
    Real.sqrt |y| ≤ a * Real.sqrt |x| + 1 := by
  have U : 2*|y| ≤ b*|x|+1 := by
    have H := abs_add_le (2*y-b*x) (b*x)
    rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_mul,abs_of_nonneg bp] at H
    linarith
  have V := mul_le_mul_of_nonneg_right hb (abs_nonneg x)
  have S := Real.sq_sqrt (abs_nonneg x)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [U,V,mul_nonneg ha (Real.sqrt_nonneg |x|),
    congrArg (fun t : ℝ => a^2*t) S]

theorem regular {L l u v : Nat} {C D : Int} (hu : u≤1) (hv : v≤1)
    (level : L+u=l+v) (book : 2*D=3^u*C+(u:Int)-3^l*(v:Int)) :
    Real.sqrt |E l D| ≤ rate v * Real.sqrt |E L C| + 1 := by
  have a : (0:ℝ) ≤ rate v := by unfold rate; split <;> norm_num
  have b : (3:ℝ)^v ≤ 2*(rate v)^2 := by
    rcases (show v=0 ∨ v=1 by omega) with h|h <;> rw [h] <;> norm_num [rate]
  apply rootBound _ _ _ _ a b (by positivity)
  rw [normalized level book]
  have z : (u:ℝ)/3^l ≤ 1 := by
    apply (div_le_one (by positivity : 0<(3:ℝ)^l)).mpr
    exact le_trans (by exact_mod_cast hu : (u:ℝ) ≤ 1) (one_le_pow₀ (by norm_num))
  have vv : (v:ℝ) ≤ 1 := by exact_mod_cast hv
  have zz : (0:ℝ) ≤ (u:ℝ)/3^l := by positivity
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) v]

def childW (H M L p b : Nat) : ℝ :=
  let u := bit H (p+L) b
  let v := bit M p b
  let A := next H (p+L) b
  let B := next M p b
  if v ≤ L+u then W (L+u-v) (gap A B (L+u-v)) else W 1 (gap B A 1)

theorem weightBound {L l v : Nat} {C D : Int} (hl : L-1≤l)
    (h : Real.sqrt |E l D| ≤ rate v * Real.sqrt |E L C| + 1) :
    W l D ≤ rate v * (64/63 * W L C) + lam^(L-1) := by
  have pos : 0<lam := by norm_num [lam]
  have small : lam≤1 := by norm_num [lam]
  have R : 0≤rate v := by unfold rate; split <;> norm_num
  have P : lam^l ≤ lam^(L-1) := pow_le_pow_of_le_one pos.le small hl
  have Q : lam^l ≤ 64/63*lam^L := by
    refine P.trans ?_
    cases L with
    | zero => norm_num
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      unfold lam
      exact le_of_eq (by ring)
  unfold W
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg pos.le l)).trans ?_
  have S := mul_le_mul_of_nonneg_right Q (mul_nonneg R (Real.sqrt_nonneg |E L C|))
  linarith only [P,S]

theorem oneChild (H M L p b : Nat) :
    childW H M L p b ≤ rate (bit M p b) * (64/63 * W L (gap H M L)) + lam^(L-1) := by
  have hu : bit H (p+L) b ≤ 1 := by unfold bit; omega
  have hv : bit M p b ≤ 1 := by unfold bit; omega
  unfold childW
  dsimp only
  rcases transition H M L p b with ⟨le,_,book⟩ | ⟨zero,u,v,_,book⟩
  · rw [if_pos le]
    apply weightBound (by omega)
    exact regular hu hv (by omega) book
  · rw [if_neg (by omega : ¬bit M p b ≤ L+bit H (p+L) b),v]
    subst L
    apply weightBound (by decide)
    have S := regular (L:=0) (l:=1) (u:=1) (v:=0) (C:= -gap H M 0)
      (D:=gap (next M p b) (next H (p+0) b) 1) (by decide) (by decide)
      (by decide) (by rw [book]; ring)
    have neg : E 0 (-gap H M 0) = -E 0 (gap H M 0) := by simp [E]
    rw [neg,abs_neg] at S
    exact S.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num [rate] : rate 0 ≤ rate 1) (Real.sqrt_nonneg _)) le_rfl)

theorem mean (H M L p : Nat) :
    (childW H M L p 0 + childW H M L p 1)/2 ≤
      62/63 * W L (gap H M L) + lam^(L-1) := by
  have A := oneChild H M L p 0
  have B := oneChild H M L p 1
  have N : 0 ≤ W L (gap H M L) := by unfold W lam; positivity
  rcases halves M p with ⟨e,f⟩ | ⟨e,f⟩ <;>
    rw [e] at A <;> rw [f] at B <;> norm_num [rate] at A B <;> linarith only [A,B,N]

theorem tie (H M p : Nat) :
    (childW H M 0 p 0 + childW H M 0 p 1)/2 ≤
      62/63 * W 0 (gap H M 0) + 1 := by
  simpa using mean H M 0 p

end Mer316
