import Origin162
namespace Incoming
open TerrasClock (orbit oddCount shortcut)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- 73 binary steps suffice for the selected exponent. -/
def twoMod (m : Nat) : Nat → Nat → Nat
 | 0, _ => 1%m
 | k+1, e =>
   let u := twoMod m k (e/2)
   (2^(e%2)*u*u)%m

theorem twoMod_eq (m k e : Nat) (lim : e<2^k) : twoMod m k e=2^e%m := by
  induction k generalizing e with
  | zero =>
    rw [show e=0 by omega,twoMod,Nat.pow_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at lim
    simp only [twoMod,ih (e/2) (by omega)]
    rw [Nat.mul_mod_mod,Nat.mul_right_comm (2^(e%2)),Nat.mul_mod_mod,←Nat.pow_add,←Nat.pow_add,
      show e%2+e/2+e/2=e by omega]

def mark (t : Nat) := 2^(35+162*t)%3^50=1342177277
def seed28 : Nat := 33104629393929314343

theorem markOfDigits (t : Nat) (lt : 35+162*t<2^73)
    (test : twoMod (3^50) 73 (35+162*t)=1342177277) : mark t :=
  (twoMod_eq _ _ _ lt).symm.trans test

theorem boundaryRoot : mark seed28 :=
  markOfDigits seed28 (by decide +kernel) (by decide +kernel)

theorem shiftPeriod (s v : Nat) : mark (s+3^45*v) ↔ mark s := by
  have st : 2^(162*3^45)%3^50 = 1 := by
    obtain ⟨k,eq,_⟩ := lift3 49
    rw [show 162*3^45=2*3^49 by decide,eq,Nat.add_mul_mod_self_left]
  unfold mark
  rw [Nat.mul_add,←Nat.add_assoc,Nat.pow_add,←Nat.mul_assoc 162]
  generalize 162*3^45=n at st ⊢
  rw [Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^n),st,Nat.one_pow,
    show 1%3^50=1 by decide,Nat.mul_one,Nat.mod_mod]

theorem cancel2 (d n a : Nat) (div : 3^d ∣ 2^n*a) : 3^d ∣ a := by
  induction d generalizing a with
  | zero => exact Nat.one_dvd _
  | succ d ih =>
    have mt := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (show 1≤d+1 by omega)) div)
    change 2^n*a%3=0 at mt
    rw [Nat.mul_mod] at mt
    have unit := unitTwo n
    have dv : 3 ∣ a := by
      rcases (show 2^n%3=1 ∨ 2^n%3=2 by omega) with u|u <;> rw [u] at mt <;> omega
    obtain ⟨q,rfl⟩ := dv
    rw [Nat.pow_succ',Nat.mul_left_comm (2^n)] at div
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih _ (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) div))

theorem apart {s t : Nat} (a : mark s) (b : mark t) (le : s≤t) :
    3^45 ∣ t-s := by
  let e := 35+162*s
  let f := 162*(t-s)
  have diff : 3^50 ∣ 2^e*(2^f-1) := by
    have eq : 2^(35+162*t)=2^e*2^f := by
      rw [←Nat.pow_add,show e+f=35+162*t by unfold e f;omega]
    unfold mark at b
    rw [eq] at b
    change 2^e%3^50=1342177277 at a
    rw [Nat.mul_sub,Nat.mul_one]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (b.trans a.symm))
  have dv := order3 49 (cancel2 _ _ _ diff)
  change 2*3^49 ∣ 162*(t-s) at dv
  rw [show 2*3^49=162*3^45 by decide] at dv
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<162) dv

theorem root_iff (t : Nat) : mark t ↔ t%3^45=seed28 := by
  have rem : mark t ↔ mark (t%3^45) := by
    have h := shiftPeriod (t%3^45) (t/3^45)
    rw [Nat.mod_add_div] at h
    exact h
  rw [rem]
  have lt : seed28<3^45 := by decide
  constructor
  · intro test
    have small := Nat.mod_lt t (by decide : 0<3^45)
    rcases Nat.lt_trichotomy seed28 (t%3^45) with lower|equal|upper
    · have h := Nat.le_of_dvd (Nat.sub_pos_of_lt lower) (apart boundaryRoot test (Nat.le_of_lt lower))
      exact False.elim (Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small))
    · exact equal.symm
    · have h := Nat.le_of_dvd (Nat.sub_pos_of_lt upper) (apart test boundaryRoot (Nat.le_of_lt upper))
      exact False.elim (Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt))
  · intro e;rw [e];exact boundaryRoot

theorem exact28 {i t : Nat} (entry : 9*i+7=2^(4+162*t)) :
    Win (16*i+11) 1 28 49 ↔ t%3^45=seed28 := by
  rw [←root_iff]
  have x : orbit (16*i+11) 1=24*i+17 := by
    change shortcut (16*i+11)=_
    unfold shortcut;split <;> omega
  have p : oddCount (16*i+11) 1=1 := (MCycle.hook i).2.1
  have eq : 2^(35+162*t)=1342177277+3*(2^28*(24*i+17)+1) := by
    rw [show 35+162*t=31+(4+162*t) by omega,Nat.pow_add,←entry]
    omega
  unfold mark Win
  rw [eq,x,p]
  have cheap : 2^(49+28)*3^1 < 2^1*3^49 := by decide
  have sm : 1342177277%3^50=1342177277 := by decide
  constructor
  · rintro ⟨_,⟨w,ew⟩,_⟩
    rw [ew,←Nat.mul_assoc,show 3*3^49=3^50 by decide,Nat.add_mul_mod_self_left,sm]
  · intro e
    have dv := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (e.trans sm.symm))
    rw [Nat.add_sub_cancel_left,show 3^50=3*3^49 by decide] at dv
    exact ⟨by decide,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) dv,cheap⟩
end Incoming
