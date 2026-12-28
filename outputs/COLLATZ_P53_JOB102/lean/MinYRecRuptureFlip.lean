import MinYRecRupture
namespace MinYRecRuptureFlip
open WMinReturn911 MinYRecRupture
theorem low (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k t : Nat) (P : 0<t) :
    C (2^(k+1)*t-2) ↔ C (3^k*t-1) := by
  have H : 0<2^k*t := Nat.mul_pos (Nat.pow_pos (by decide)) P
  have E : F (2*(2^k*t)-2)=2^k*t-1 := by
    unfold F
    rw [if_pos (by omega : (2*(2^k*t)-2)%2=0)]
    omega
  rw [Nat.pow_succ',Nat.mul_assoc]
  have K := I (2*(2^k*t)-2)
  rw [E] at K
  exact K.symm.trans (oddBlock C I k t P)
theorem two (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (P : 5≤n) :
    C (4*n-5) ↔ C (9*n-10) := by
  have A : F (4*n-5)=6*n-7 := by unfold F; rw [if_neg (by omega : (4*n-5)%2≠0)];omega
  have B : F (6*n-7)=9*n-10 := by unfold F; rw [if_neg (by omega : (6*n-7)%2≠0)];omega
  have K:=I (4*n-5);have Q:=I (6*n-7)
  rw [A] at K
  rw [B] at Q
  exact K.symm.trans Q.symm
theorem highFlip (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (m t : Nat) (P : 0<t) :
    C (3^17*(2^(132+3*m+2)*t-2)-56498821) ↔ C (3^(86+2*m)*t-10) := by
  have P8 : 0<8^m := Nat.pow_pos (by decide)
  have P9 : 0<9^m := Nat.pow_pos (by decide)
  have A : 2^(132+3*m+2)*t=2^132*(8^m*(4*t)) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
    change 2^132*8^m*4*t=_
    ac_rfl
  rw [A]
  have B:=highBase C I (8^m*(4*t)) (Nat.mul_pos P8 (by omega))
  have N : 5≤3^84*(4*t) := by omega
  have K:=cycle C I m (3^84*(4*t)) N
  have E : 3^84*(8^m*(4*t))=8^m*(3^84*(4*t)) := by ac_rfl
  rw [E] at B
  have E2 : 9^m*(3^84*(4*t))=4*(3^84*(9^m*t)) := by ac_rfl
  rw [E2] at K
  have NN : 5≤3^84*(9^m*t) := by
    have H := Nat.mul_pos P9 P
    omega
  have T:=two C I (3^84*(9^m*t)) NN
  have Z : 9*(3^84*(9^m*t))=3^(86+2*m)*t := by
    rw [Nat.pow_add,Nat.pow_mul]
    change 9*(3^84*(9^m*t))=3^86*9^m*t
    rw [show 3^86=9*3^84 by decide]
    ac_rfl
  rw [Z] at T
  exact B.trans (K.trans T)
theorem both (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (m t : Nat) (P : 0<t) :
    (C (3^17*(2^(132+3*m+2)*t-2)-56498821) → C (2^(132+3*m+2)*t-2)) ↔
    (C (3^(86+2*m)*t-10) → C (3^(133+3*m)*t-1)) := by
  rw [highFlip C I m t P,show 132+3*m+2=133+3*m+1 by omega,low C I (133+3*m) t P]
end MinYRecRuptureFlip
