import MinYWeightSupport
namespace MinYWeight1075
open MinYWeightSupport
def F (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
 | 0,n => n
 | k+1,n => iter k (F n)
theorem left (t : Nat) : iter 7 (84341+165888*t)=17792+34992*t := by
  have S0 : F (84341+165888*t)=126512+248832*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (126512+248832*t)=63256+124416*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (63256+124416*t)=31628+62208*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (31628+62208*t)=15814+31104*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (15814+31104*t)=7907+15552*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (7907+15552*t)=11861+23328*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (11861+23328*t)=17792+34992*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem right (t : Nat) : iter 7 (759125+1492992*t)=17792+34992*t := by
  have S0 : F (759125+1492992*t)=1138688+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (1138688+2239488*t)=569344+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (569344+1119744*t)=284672+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (284672+559872*t)=142336+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (142336+279936*t)=71168+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (71168+139968*t)=35584+69984*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (35584+69984*t)=17792+34992*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]

theorem rankDown (t : Nat) :
  wt (28115+55296*t) sectors*(2*(28115+55296*t)+1) <
  wt (3123+6144*t) sectors*(2*(3123+6144*t)+1) := by
  have W : wt (28115+55296*t) sectors=1 := by
    apply weightOne
    · omega
    · omega
    · have R : (28115+55296*t)%2048=1491 := by omega
      rw [R]
      decide +kernel
  have L : 63472558907≤wt (3123+6144*t) sectors := by
    have H : (3123+6144*t)%2048=1075 := by omega
    unfold sectors
    simp only [wt,H,if_pos rfl]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have P := Nat.mul_le_mul_right (2*(3123+6144*t)+1) L
  rw [W]
  omega
theorem close (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat)
    (ih : ∀ j,wt j sectors*(2*j+1)<wt (3123+6144*t) sectors*(2*(3123+6144*t)+1) →
      j%2=1 → C (27*j+20)) : C (27*(3123+6144*t)+20) := by
  have shift : ∀ k n,C (iter k n) ↔ C n := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k h => intro n; exact (h (F n)).trans (I n)
  have hc := ih (28115+55296*t) (rankDown t) (by omega)
  rw [show 27*(28115+55296*t)+20=759125+1492992*t by omega] at hc
  rw [show 27*(3123+6144*t)+20=84341+165888*t by omega]
  apply (shift 7 _).mp
  rw [left]
  have z := (shift 7 _).mpr hc
  rwa [right] at z
end MinYWeight1075
