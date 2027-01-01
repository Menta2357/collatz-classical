import OddSelection
import OddSize

namespace Incoming
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 2600000

theorem binary {a b : Nat} (apos : 0<a) (unit : b%2=1) (k : Nat) :
    ∃ u v, u<2^k ∧ a+b*u=1+2^k*v := by
  induction k with
  | zero => exact ⟨0,a-1,by decide,by simp;omega⟩
  | succ k ih =>
    obtain ⟨u,v,lt,eq⟩ := ih
    by_cases h : v%2=0
    · obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero h
      exact ⟨u,w,by rw [Nat.pow_succ];omega,by rw [eq,hw,Nat.pow_succ,Nat.mul_assoc]⟩
    · obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero (by omega : (v+b)%2=0)
      refine ⟨u+2^k,w,by rw [Nat.pow_succ];omega,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,eq,Nat.pow_succ,Nat.mul_assoc,←hw,Nat.mul_add,
          Nat.mul_comm b (2^k),Nat.add_assoc]

theorem keep {r n t : Nat} (ok : Clear r n t) (tp : 0<t) (u : Nat) :
    Clear r n (t+3^n*u) := by
  intro l lt j h
  unfold Block at h
  rw [rawAdd r j l t _ tp] at h
  have dvd : 3^(j+(l+1)) ∣ 3^j*(2^(l+(r-j))*(3^n*u)) := by
    rw [show 3^j*(2^(l+(r-j))*(3^n*u))=3^(j+n)*(2^(l+(r-j))*u) by
      rw [Nat.pow_add 3];ac_rfl]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  exact ok l lt j ((Nat.dvd_add_iff_left dvd).mpr h)

def Prefix (z r : Nat) := ∀ j, j≤r → ∀ l d, ¬Win z j l d

theorem chooseTail {r c : Nat} (rp : 0<r) (mod : 2^r%9=1) (init : Initial c) :
    ∃ t v, 0<t ∧ t%9=c ∧ t<2^r*3^(15*(r+r)) ∧ 3^r*t=1+2^r*v ∧
      Clear r (15*(r+r)) t := by
  let n := 15*(r+r)
  have big : 2≤n := by unfold n;omega
  obtain ⟨t,res,cap,ok⟩ := chooseDigits mod init n big
  have tp : 0<t := by unfold Initial at init;omega
  have two : (3^r*3^n)%2=1 := by
    rw [←Nat.pow_add,Nat.pow_mod,show 3%2=1 by decide,Nat.one_pow]
  obtain ⟨u,v,lt,e⟩ := binary (Nat.mul_pos (Nat.pow_pos (n:=r) (by decide : 0<3)) tp) two r
  have dvd : 9 ∣ 3^n*u := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 big) u
  refine ⟨t+3^n*u,v,by omega,?_,?_,?_,keep ok tp u⟩
  · have := Nat.mod_eq_zero_of_dvd dvd
    omega
  · change t+3^n*u < 2^r*3^n
    have le := Nat.mul_le_mul_right (3^n) lt
    rw [Nat.succ_mul,Nat.mul_comm u] at le
    omega
  · rw [Nat.mul_add,←Nat.mul_assoc (3^r) (3^n),e]

theorem fullPrefix {r z t : Nat} (run : z+1=2^r*t)
    (size : t<2^r*3^(15*(r+r))) (ok : Clear r (15*(r+r)) t) :
    Prefix z r := by
  intro j cut l d win
  obtain ⟨blk,q,_,cheap,short⟩ := winningOdd run cut win
  have h := Nat.lt_trans short (Nat.mul_lt_mul_of_pos_left size (Nat.pow_pos (by decide)))
  rw [←Nat.mul_assoc,←Nat.pow_add] at h
  have lt := boundShift (Nat.le_refl _) cheap h
  exact ok l lt j blk
end Incoming
