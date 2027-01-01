import Canonical

namespace Incoming
set_option maxHeartbeats 2400000

theorem cube (a : Nat) :
    (1+3*a)^3 = 1+9*(a+3*(a*a+a*a*a)) := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem lift3 (n : Nat) :
    ∃ t, 2^(2*3^n)=1+3^(n+1)*t ∧ t%3=1 := by
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,eq,mod⟩ := ih
    let a := 3^n*t
    refine ⟨t+3*(t*a+t*a*a),?_,by omega⟩
    rw [Nat.pow_succ 3 n,←Nat.mul_assoc, Nat.pow_mul,eq]
    have e : 3^(n+1)*t=3*a := by unfold a;rw [Nat.pow_succ',Nat.mul_assoc]
    have f : 3^(n+1+1)=9*3^n := by rw [Nat.pow_succ',Nat.pow_succ' (n:=n),←Nat.mul_assoc]
    rw [e,cube,f,Nat.mul_assoc 9 (3^n)]
    have mid : 3^n*(t+3*(t*a+t*a*a))=a+3*(a*a+a*a*a) := by
      rw [Nat.mul_add,Nat.mul_left_comm _ 3,Nat.mul_add]
      unfold a
      simp only [Nat.mul_assoc]
    rw [mid]

theorem times3 {p w : Nat} (div : 3 ∣ p) (res : w%3=1) (k : Nat) :
    ∃ u, (1+p*w)^k=1+p*u ∧ u%3=k%3 := by
  induction k with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨u,eq,mod⟩ := ih
    refine ⟨w+u*(1+p*w),?_,?_⟩
    · rw [Nat.pow_succ,eq,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add p w,←Nat.add_assoc]
    · have h := Nat.mod_eq_zero_of_dvd div
      rw [Nat.add_mod,res,Nat.mul_mod,mod,Nat.add_mod 1 (p*w),Nat.mul_mod p,h,Nat.zero_mul,show (1%3+0%3)%3=1 by decide,Nat.mul_one]
      omega

theorem order3 {l : Nat} (n : Nat) (dvd : 3^(n+1) ∣ 2^l-1) : 2*3^n ∣ l := by
  induction n with
  | zero =>
    have h : 2^l%3=1 := by
      have := Nat.one_le_pow l 2 (by decide)
      change 3 ∣ 2^l-1 at dvd
      omega
    conv at h => lhs;rw [←Nat.mod_add_div l 2,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,
      Nat.pow_mod (2^2),show 2^2%3=1 by decide,Nat.one_pow]
    by_cases zero : l%2=0
    · exact Nat.dvd_of_mod_eq_zero zero
    rw [show l%2=1 by omega] at h
    omega
  | succ n ih =>
    obtain ⟨a,eq⟩ := ih (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) dvd)
    obtain ⟨w,ew,hw⟩ := lift3 n
    obtain ⟨u,eu,hu⟩ := times3 (Nat.pow_dvd_pow 3 (by omega : 1≤n+1)) hw a
    rw [eq,Nat.pow_mul,ew,eu,Nat.add_sub_cancel_left,Nat.pow_succ 3 (n+1)] at dvd
    have ua := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<3)) dvd)
    rw [eq,Nat.pow_succ,←Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))

end Incoming
