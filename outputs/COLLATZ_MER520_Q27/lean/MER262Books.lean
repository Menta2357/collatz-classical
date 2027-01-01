import TerrasClock
import Mathlib.Tactic.Ring

namespace MER262
open TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem bounds (n t : Nat) :
    ∃ p ≤ t, 3^p*(n+1) ≤ 2^t*orbit n t+2^p ∧
             2^t*(orbit n t+1) ≤ 3^p*(n+2^(t-p)) := by
  induction t with
  | zero => exact ⟨0,by decide,by simp [orbit],by simp [orbit]⟩
  | succ t ih =>
    obtain ⟨p,hp,L,H⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (orbit n t) with e|e
    · have h := shortcut_even e
      refine ⟨p,by omega,?_,?_⟩
      · rw [Nat.pow_succ,orbit_succ,Nat.mul_assoc,h]
        exact L
      · have d : 2^t ≤ 3^p*2^(t-p) := by
          have R := Nat.mul_le_mul_right (2^(t-p)) (Nat.pow_le_pow_left (by decide : (2:Nat) ≤ 3) p)
          rwa [←Nat.pow_add,Nat.add_sub_of_le hp] at R
        rw [Nat.pow_succ,orbit_succ,Nat.mul_assoc,Nat.mul_add,h,show t+1-p=t-p+1 by omega,Nat.pow_succ]
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at H
        rw [Nat.mul_one,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc (3^p) (2^(t-p))]
        omega
    · have h := shortcut_odd e
      refine ⟨p+1,by omega,?_,?_⟩
      · have d := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hp
        rw [Nat.pow_succ 3,Nat.pow_succ 2 t,Nat.pow_succ 2 p,orbit_succ,
            Nat.mul_assoc (2^t),h]
        rw [Nat.mul_comm (3^p) 3,Nat.mul_assoc 3,Nat.mul_add (2^t),
            Nat.mul_left_comm (2^t) 3,Nat.mul_one]
        omega
      · have D : 2*(shortcut (orbit n t)+1)=3*(orbit n t+1) := by omega
        rw [Nat.pow_succ 2,Nat.pow_succ 3,orbit_succ,Nat.mul_assoc (2^t),D,
            Nat.mul_left_comm (2^t) 3,Nat.mul_comm (3^p) 3,Nat.mul_assoc 3,
            show t+1-(p+1)=t-p by omega]
        exact Nat.mul_le_mul_left 3 H

theorem uniqueFactor {a b u e : Nat} (small : e<u)
    (lo : a*u ≤ b*u+e) (hi : b*u ≤ a*u+e) : a=b := by
  by_cases h : a<b
  · have H := Nat.mul_le_mul_right u h
    rw [Nat.succ_mul] at H
    omega
  by_cases h' : b<a
  · have H := Nat.mul_le_mul_right u h'
    rw [Nat.succ_mul] at H
    omega
  omega

theorem twoUnit (n : Nat) : 2^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    omega

theorem earlyLate (u z k d b c : Nat) (big : 2^400≤u) (E : z+1=3^181*u)
    (hk : k≤180) (bc : c≤b) (b3 : b≤3)
    (hit : b*orbit z k+c=2^d*u) : False := by
  obtain ⟨p,hp,L,H⟩ := bounds z k
  have lp : 2^p ≤ 2^k := Nat.pow_le_pow_right (by decide) hp
  have lo : 3^(p+181)*u ≤ 2^k*(orbit z k+1) := by
    rw [Nat.pow_add,Nat.mul_assoc,←E,Nat.mul_add (2^k),Nat.mul_one]
    omega
  have hi : 2^k*(orbit z k+1) ≤ 3^(p+181)*u + 3^180 := by
    have U : 3^p*2^(k-p) ≤ 3^180 := by
      have h := Nat.mul_le_mul_left (3^p) (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) (k-p))
      rw [←Nat.pow_add,Nat.add_sub_of_le hp] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.pow_add,Nat.mul_assoc,←E,Nat.mul_add (3^p),Nat.mul_one]
    rw [Nat.mul_add (3^p)] at H
    exact H.trans (Nat.add_le_add (Nat.le_add_right _ _) U)
  have mid : b*(2^k*(orbit z k+1)) + 2^k*c = 2^(k+d)*u + 2^k*b := by
    rw [Nat.pow_add,Nat.mul_assoc (2^k) (2^d),←hit]
    ring
  have h1 := Nat.mul_le_mul_left b lo
  have h2 := Nat.mul_le_mul_left b hi
  rw [←Nat.mul_assoc b (3^(p+181))] at h1
  rw [Nat.mul_add b,←Nat.mul_assoc b (3^(p+181))] at h2
  have h3 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hk) b3
  have h4 := Nat.mul_le_mul_right (3^180) b3
  have h5 := Nat.mul_le_mul_left (2^k) bc
  have eq : 2^(k+d) = b*3^(p+181) :=
    uniqueFactor (u:=u) (e:=3^181) (by omega) (by omega) (by omega)
  have D : 3 ∣ 2^(k+d) := by
    rw [eq,show p+181=(p+180)+1 by omega,Nat.pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact twoUnit _ (Nat.mod_eq_zero_of_dvd D)

theorem tailBound (n k : Nat) : 2^k*(orbit n k+1) ≤ 3^k*(n+1) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h : 2*(shortcut (orbit n k)+1) ≤ 3*(orbit n k+1) := by
      unfold shortcut
      split <;> omega
    rw [Nat.pow_succ,orbit_succ,Nat.mul_assoc,Nat.pow_succ 3,Nat.mul_comm (3^k) 3,Nat.mul_assoc 3]
    have R := Nat.mul_le_mul_left (2^k) h
    rw [Nat.mul_left_comm (2^k) 3] at R
    exact R.trans (Nat.mul_le_mul_left 3 ih)

theorem tail180 (n k : Nat) (hk : k≤180) :
    2^180*(orbit n k+1) ≤ 3^180*(n+1) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) d) (tailBound n k)
  rw [←Nat.mul_assoc,←Nat.mul_assoc (3^d),←Nat.pow_add,←Nat.pow_add,Nat.add_comm d k,←hd] at h
  exact h

theorem lateLate (u z l k : Nat) (big : 2^400≤u) (E : z+1=3^181*u)
    (hl : l≤180) (hk : k≤180) : orbit u l ≠ orbit z k := by
  obtain ⟨p,hp,L,_⟩ := bounds z k
  have a := Nat.mul_le_mul_left (z+1) (show 1≤(3:Nat)^p by exact Nat.pow_pos (by decide : 0<(3:Nat)))
  rw [Nat.mul_one,Nat.mul_comm (z+1)] at a
  have b := Nat.mul_le_mul_right (orbit z k) (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hk)
  have c := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (hp.trans hk)
  have H := tail180 u l hl
  intro hit
  rw [hit,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at H
  omega

