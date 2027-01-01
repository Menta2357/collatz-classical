import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.CogenticDoubleReserve

open StagedCylinder (Segment)
open A2SecondSwitchWordCompiler (ValWord total cost compile_word)
open A2CertifiedLanding (PaidMeeting)

def source (m X : Nat) : Nat := 2^(m-1)*((16*X-1)/3^(m+1))-1

private def word (n : Nat) : List Nat := ((List.replicate n 1 ++ [2]) ++ [1]) ++ [2]

private theorem onesBook (n : Nat) :
    total (List.replicate n 1)=n ∧ cost (List.replicate n 1)+2^n=3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [List.replicate_succ,List.length_replicate,total,cost,ih.1,Nat.pow_succ]
    omega

private theorem wordBook (n : Nat) :
    (word n).length=n+3 ∧ total (word n)=n+5 ∧ cost (word n)=3^(n+3)+2^(n+1) := by
  obtain ⟨clock,onesCost⟩ := onesBook n
  simp only [word,List.length_append,List.length_replicate,List.length_singleton,
    A2SecondSwitchWordCompiler.total_snoc,A2SecondSwitchWordCompiler.cost_snoc,
    clock,Nat.pow_succ]
  simp only [true_and,Nat.mul_assoc,Nat.reduceMul]
  omega

/-- The high reserve already implies the primary divisibility by nine. -/
theorem primary_reserve {m X : Nat} (large : 3≤m) (high : 3^(m+1) ∣ 16*X-1)
    (oddX : X%2=1) : 9 ∣ 2*X+1 := by
  have nine : 9 ∣ 3^(m+1) := Nat.pow_dvd_pow 3 (by omega : 2≤m+1)
  have h := (Nat.dvd_iff_mod_eq_zero).1 (Nat.dvd_trans nine high)
  have xPos : 0<X := by omega
  change (16*X-1)%9=0 at h
  omega

/-- The exact book compiles a physical word of (m-2) ones,
    then valuations (2,1,2). The odd endpoint makes every valuation exact. -/
theorem source_physical {m X : Nat} (large : 3≤m) (oddX : X%2=1)
    (high : 3^(m+1) ∣ 16*X-1) :
    0<source m X ∧ source m X%2=1 ∧
      Segment (source m X) X (m+1) (m+3) (3^(m+1)+2^(m-1)) ∧
      3^(m+1)*(source m X+1)=2^(m-1)*(16*X-1) := by
  obtain ⟨r,rfl⟩ : ∃ r : Nat, m=r+3 := ⟨m-3,by omega⟩
  let v := (16*X-1)/3^(r+4)
  let w := 2^(r+2)*v-1
  have factor : 3^(r+4)*v=16*X-1 := Nat.mul_div_cancel' high
  have xPos : 0<X := by omega
  have vPos : 0<v := by
    have nonzero : v≠0 := by intro zero; rw [zero,Nat.mul_zero] at factor; omega
    exact Nat.pos_of_ne_zero nonzero
  have scale : 2≤2^(r+2) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤r+2)
  have wide : 2≤2^(r+2)*v := by
    calc
      2 ≤ 2^(r+2) := scale
      _ = 2^(r+2)*1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ vPos
  have wNext : w+1=2^(r+2)*v := by dsimp [w]; omega
  have wPos : 0<w := by omega
  have evenProduct : (2^(r+2)*v)%2=0 := by
    rw [show r+2=(r+1)+1 by omega,Nat.pow_succ,Nat.mul_mod,Nat.mul_mod]
    simp
  have wOdd : w%2=1 := by omega
  have aligned : 3^(r+4)*(w+1)=2^(r+2)*(16*X-1) := by
    rw [wNext,← factor]
    ac_rfl
  have book : 2^(r+6)*X=3^(r+4)*w+(3^(r+4)+2^(r+2)) := by
    calc
      _ = 2^(r+2)*(16*X) := by
        rw [show r+6=(r+2)+4 by omega,Nat.pow_add]
        ac_rfl
      _ = 2^(r+2)*(16*X-1+1) := congrArg (2^(r+2)*·) (by omega)
      _ = 2^(r+2)*(16*X-1)+2^(r+2) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [← aligned,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  obtain ⟨returns,divisions,additive⟩ := wordBook (r+1)
  have valuation : ValWord (word (r+1)) := by
    intro a membership
    simp only [word,List.mem_append,List.mem_singleton] at membership
    rcases membership with ((ones | two) | one) | two
    · have h := List.eq_of_mem_replicate ones
      omega
    · omega
    · omega
    · omega
  have result := compile_word (word (r+1)) wPos wOdd xPos oddX valuation
    (by simpa only [returns,divisions,additive] using book)
  exact ⟨wPos,wOdd,by simpa only [returns,divisions,additive] using result,aligned⟩

theorem price_iff {m X N : Nat} (large : 3≤m) (oddX : X%2=1)
    (high : 3^(m+1) ∣ 16*X-1) :
    source m X<N ↔ 2^(m-1)*(16*X-1)<3^(m+1)*(N+1) := by
  rw [← (source_physical large oddX high).2.2.2,
    Nat.mul_lt_mul_left (Nat.pow_pos (by decide) : 0<3^(m+1))]
  omega

/-- Both independent physical books are carried into the established
    payment interface. The input history keeps its original seed. -/
theorem paid_capture {m N X j S B : Nat} (history : Segment N X j S B)
    (large : 3≤m) (oddX : X%2=1) (high : 3^(m+1) ∣ 16*X-1)
    (price : 2^(m-1)*(16*X-1)<3^(m+1)*(N+1)) : PaidMeeting N := by
  obtain ⟨pos,odd,auxiliary,_⟩ := source_physical large oddX high
  exact ⟨source m X,X,j,S,B,m+1,m+3,3^(m+1)+2^(m-1),
    pos,odd,(price_iff large oddX high).2 price,by omega,oddX,history,auxiliary⟩

private theorem cube_add_one (u : Nat) :
    u^3+1=(u+1)*(u*u+1-u) := by
  have expanded : (u+1)*(u*u+1)=(u+1)*u+(u^3+1) := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.add_mul,Nat.mul_add]
    ac_rfl
  rw [Nat.mul_sub,expanded]
  omega

private theorem pow3_reserve (m : Nat) : 3^(m+1) ∣ 2^(3^m)+1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    let u := 2^(3^m)
    have small : 3 ∣ 3^(m+1) := Nat.pow_dvd_pow 3 (by omega : 1≤m+1)
    have modPlus : (u+1)%3=0 := (Nat.dvd_iff_mod_eq_zero).1 (Nat.dvd_trans small ih)
    have residue : u%3=2 := by omega
    have sameMod : (u*u+1)%3=u%3 := by
      rw [Nat.add_mod,Nat.mul_mod,residue]
    have second : 3 ∣ u*u+1-u :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sameMod)
    rw [Nat.pow_succ 3 (m+1),Nat.pow_succ 3 m,Nat.pow_mul 2 (3^m) 3]
    change 3^(m+1)*3 ∣ u^3+1
    rw [cube_add_one]
    exact Nat.mul_dvd_mul ih second

private theorem cancel_two_pow {d z : Nat} (oddD : d%2=1) (n : Nat)
    (proportional : d ∣ 2^n*z) : d ∣ z := by
  induction n with
  | zero => simpa using proportional
  | succ n ih =>
    have eqLeft : 2*(2^n*z)=2^(n+1)*z := by rw [Nat.pow_succ]; ac_rfl
    rw [← eqLeft] at proportional
    obtain ⟨q,hq⟩ := proportional
    have parity := congrArg (· % 2) hq
    change (2*(2^n*z))%2=(d*q)%2 at parity
    rw [Nat.mul_mod 2 _ 2,Nat.mul_mod d q 2,oddD] at parity
    have evenQ : q%2=0 := by simpa using parity.symm
    obtain ⟨r,half⟩ := Nat.dvd_of_mod_eq_zero evenQ
    have eq : 2*(2^n*z)=2*(d*r) := by rw [hq,half]; ac_rfl
    exact ih ⟨r,Nat.mul_left_cancel (by decide : 0<2) eq⟩

/-- The phase equation at valuation (5+3^m) supplies the high reserve.
    Only the required divisibility is used here. -/
theorem phase_high {m X : Nat} (oddX : X%2=1)
    (phase : 3^(m+1) ∣ 2^(4+3^m)*X+1) : 3^(m+1) ∣ 16*X-1 := by
  have xPos : 0<X := by omega
  have split : 2^(3^m)*(16*X-1)+(2^(3^m)+1)=2^(4+3^m)*X+1 := calc
    _ = 2^(3^m)*(16*X-1+1)+1 := by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    _ = 2^(3^m)*(16*X)+1 := congrArg (fun y => 2^(3^m)*y+1) (by omega)
    _ = _ := by rw [Nat.pow_add 2 4 (3^m)]; ac_rfl
  have left : 3^(m+1) ∣ 2^(3^m)*(16*X-1) := by
    apply (Nat.dvd_add_iff_left (pow3_reserve m)).mpr
    rw [split]
    exact phase
  have oddPow : 3^(m+1)%2=1 := by rw [Nat.pow_mod]; simp
  exact cancel_two_pow oddPow _ left

/-- Compose the physical phase with the earlier history before paying.
    The required ternary divisibility follows from the raw physical book. -/
theorem paid_after_phase {m h N A X j S B : Nat}
    (history : Segment N A j S B)
    (suffix : Segment A X (h+1) (h+(5+3^m)) (3^(h+1)-2^(h+1)))
    (large : 3≤m) (long : m+1≤h) (oddX : X%2=1)
    (price : 2^(m-1)*(16*X-1)<3^(m+1)*(N+1)) : PaidMeeting N := by
  have bound : 2^(h+1)≤3^(h+1) := Nat.pow_le_pow_left (by decide) _
  have book := suffix.book
  have phase : 2^(h+1)*(2^(4+3^m)*X+1)=3^(h+1)*(A+1) := calc
    _ = 2^(h+(5+3^m))*X+2^(h+1) := by
      rw [show h+(5+3^m)=(h+1)+(4+3^m) by omega,Nat.pow_add 2 (h+1) (4+3^m),
        Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    _ = _ := by rw [book,Nat.mul_add,Nat.mul_one]; omega
  have scaled : 3^(m+1) ∣ 2^(h+1)*(2^(4+3^m)*X+1) := by
    rw [phase]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (Nat.dvd_mul_right _ _)
  have oddPow : 3^(m+1)%2=1 := by rw [Nat.pow_mod]; simp
  exact paid_capture (StagedCylinder.compose history suffix) large oddX
    (phase_high oddX (cancel_two_pow oddPow _ scaled)) price

end CollatzCharacterBridge.CogenticDoubleReserve
