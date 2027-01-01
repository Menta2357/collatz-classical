import R370RationalMajorant
import R370State
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace R370PhysicalMajorant
open R370Multi

def separation (s : State) : ℚ := |(s.B : ℚ)| / (3:ℚ)^s.d

theorem second_le (s : State) (e : Nat) : second s e ≤ 1 := by
  unfold second
  omega

theorem powRat (d : Nat) : (p d : ℚ) = (3:ℚ)^d := by
  unfold p
  norm_cast

theorem normalize_abs (q : Nat) (C : Int) :
    separation (normalize q C) = |(C:ℚ)| / (3:ℚ)^q := by
  unfold separation normalize
  split
  · rename_i h
    simp [h.1,abs_neg]
  · rfl

theorem num_even (s : State) (e : Nat) :
    num s e (second s e) % 2 = 0 := by
  have P (d : Nat) : p d % 2 = 1 := by
    have := odd3 d; unfold p; omega
  unfold num
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod,P,Int.one_mul,
      Int.mul_emod,P,Int.one_mul]
  unfold second
  omega

theorem cast_half (v : Int) (h : v%2=0) :
    ((v/2 : Int):ℚ) = (v:ℚ)/2 := by
  have H : 2*(v/2)=v := by omega
  have H' : (2:ℚ)*((v/2:Int):ℚ)=(v:ℚ) := by exact_mod_cast H
  linarith

theorem sep_nonnegative (s : State) : 0 ≤ separation s := by
  unfold separation; exact div_nonneg (abs_nonneg _) (by positivity)

theorem nonnegative_child (s : State) (e : Nat) (he : e≤1)
    (hn : e≤s.d+second s e) :
    separation (child s e) ≤ (3:ℚ)^e * separation s/2 + 1/2 := by
  let f := second s e
  let q := s.d+f-e
  have hf : f≤1 := second_le s e
  have qeq : f+s.d=q+e := by unfold q f at *; omega
  have expEq : (3:ℚ)^f*(3:ℚ)^s.d=(3:ℚ)^q*(3:ℚ)^e := by
    rw [←pow_add,←pow_add,qeq]
  have hq : (0:ℚ)<(3:ℚ)^q := by positivity
  have hd : (0:ℚ)<(3:ℚ)^s.d := by positivity
  have hq1 : (1:ℚ)≤(3:ℚ)^q := one_le_pow₀ (by norm_num)
  have heq : (e:ℚ)≤1 := by exact_mod_cast he
  have hfq : (f:ℚ)≤1 := by exact_mod_cast hf
  have he0 : (0:ℚ)≤e := by positivity
  have hf0 : (0:ℚ)≤f := by positivity
  have half : ((num s e f/2:Int):ℚ) = (num s e f:ℚ)/2 := cast_half _ (num_even s e)
  have form : (num s e f:ℚ) = (3:ℚ)^f*(s.B:ℚ)+f-(3:ℚ)^q*e := by
    unfold num; push_cast; rw [powRat,powRat]
  have norm : ((num s e f/2:Int):ℚ)/(3:ℚ)^q =
      (3:ℚ)^e*((s.B:ℚ)/(3:ℚ)^s.d)/2+((f:ℚ)/(3:ℚ)^q)/2-e/2 := by
    rw [half,form]
    field_simp
    linear_combination 8*(3:ℚ)^q*(s.B:ℚ)*expEq
  have hsmall : (f:ℚ)/(3:ℚ)^q ≤ 1 := (div_le_one hq).2 (le_trans hfq hq1)
  have hsmall0 : 0≤(f:ℚ)/(3:ℚ)^q := div_nonneg hf0 hq.le
  have err : |((f:ℚ)/(3:ℚ)^q)/2-e/2|≤1/2 := by
    apply abs_le.mpr; constructor <;> linarith
  have ch : child s e = normalize q (num s e f/2) := by
    unfold child; dsimp only; rw [if_neg (not_lt.mpr hn)]
  rw [ch,normalize_abs,←abs_of_pos hq,←abs_div,norm]
  -- Raw absolute-value bound uses the additive error separately.
  rw [add_sub_assoc]
  calc
    |(3:ℚ)^e*((s.B:ℚ)/(3:ℚ)^s.d)/2+(((f:ℚ)/(3:ℚ)^q)/2-e/2)| ≤
        |(3:ℚ)^e*((s.B:ℚ)/(3:ℚ)^s.d)/2|+|((f:ℚ)/(3:ℚ)^q)/2-e/2| := abs_add_le _ _
    _ ≤ (3:ℚ)^e*separation s/2+1/2 := by
      unfold separation
      rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℚ)≤3),
          abs_div,abs_of_pos hd,abs_of_nonneg (by norm_num : (0:ℚ)≤2)]
      exact add_le_add_left err _
theorem swapped_child (s : State) (e : Nat) (he : e≤1)
    (hn : s.d+second s e<e) :
    separation (child s e) ≤ separation s/2 + 1/2 := by
  have hd : s.d=0 := by omega
  have he1 : e=1 := by omega
  have hf : second s e=0 := by omega
  have hp : (s.B+1)%2=0 := by unfold second at hf; rw [he1] at hf; omega
  have hev : (1-3*s.B)%2=0 := by omega
  have half := cast_half (1-3*s.B) hev
  have ch : child s e = ⟨1,(1-3*s.B)/2⟩ := by unfold child; dsimp only; rw [if_pos hn]
  rw [ch]
  unfold separation
  dsimp only
  rw [hd,pow_zero,div_one,pow_one,half]
  push_cast
  have eq : ((1-3*(s.B:ℚ))/2)/3 = -(s.B:ℚ)/2+1/6 := by ring
  have absEq : |((1-3*(s.B:ℚ))/2)|/3 = |((1-3*(s.B:ℚ))/2)/3| := by
    simpa only [abs_of_pos (by norm_num : (0:ℚ)<3)] using (abs_div ((1-3*(s.B:ℚ))/2) 3).symm
  rw [absEq,eq]
  calc
    |-(s.B:ℚ)/2+1/6| ≤ |-(s.B:ℚ)/2|+|(1:ℚ)/6| := abs_add_le _ _
    _ ≤ |(s.B:ℚ)|/2+1/2 := by
      rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℚ)<2),
          abs_of_pos (by norm_num : (0:ℚ)<1/6)]
      linarith

def multiplier (s : State) (e : Nat) : Nat :=
  if s.d+second s e<e then 0 else e

theorem child_separation (s : State) (e : Nat) (he : e≤1) :
    separation (child s e) ≤ (3:ℚ)^(multiplier s e)*separation s/2+1/2 := by
  unfold multiplier
  split
  · rename_i h
    simpa using swapped_child s e he h
  · rename_i h
    exact nonnegative_child s e he (Nat.le_of_not_gt h)

theorem height_norm (q : Nat) (C : Int) : (normalize q C).d=q := by
  unfold normalize; split
  · rename_i h; exact h.1.symm
  · rfl

theorem child_height (s : State) (e : Nat) :
    (child s e).d = if s.d+second s e<e then 1 else s.d+second s e-e := by
  unfold child; dsimp only; split <;> simp [height_norm]

end R370PhysicalMajorant
