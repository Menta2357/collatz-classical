import WMinNormalizedRegionCore
namespace MinYRecRupture
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
def high : Prog := ⟨703105925283132820554075861340792931290026138101,703105925283132820554075861340792931290340917248⟩
def z : Prog := ⟨11972515182562019788602740026717047105676,11972515182562019788602740026717047105681⟩
theorem run132 : run high 132=some z := by decide +kernel
theorem highBase (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) (ht : 0<t) :
    C (3^17*(2^132*t-2)-56498821) ↔ C (3^84*t-5) := by
  have H := runSound C I (t-1) 132 high z run132
  have L : high.at (t-1)=3^17*(2^132*t-2)-56498821 := by simp only [high,Prog.at];omega
  have R : z.at (t-1)=3^84*t-5 := by simp only [z,Prog.at];omega
  rwa [L,R] at H
theorem oddStep (n : Nat) (h : 0<n) : F (2*n-1)=3*n-1 := by
  unfold F
  rw [if_neg (by omega : (2*n-1)%2≠0)]
  omega
theorem oddBlock (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h t : Nat) (P : 0<t) :
    C (2^h*t-1) ↔ C (3^h*t-1) := by
  induction h generalizing t with
  | zero => simp
  | succ h ih =>
    have H : 0<2^h*t := Nat.mul_pos (Nat.pow_pos (by decide)) P
    have H3 : 0<3*t := by omega
    rw [Nat.pow_succ',Nat.mul_assoc]
    have K:=I (2*(2^h*t)-1)
    rw [oddStep _ H] at K
    have Q : 3*(2^h*t)=2^h*(3*t) := by ac_rfl
    rw [Q] at K
    have E:=ih (3*t) H3
    have T : 3^h*(3*t)=3^(h+1)*t := by rw [←Nat.mul_assoc,Nat.pow_succ]
    rw [T] at E
    exact K.symm.trans E
theorem cycleStep (n : Nat) (h : 0<n) :
    F (8*n-5)=12*n-7 ∧ F (12*n-7)=18*n-10 ∧ F (18*n-10)=9*n-5 := by
  unfold F
  rw [if_neg (by omega : (8*n-5)%2≠0),if_neg (by omega : (12*n-7)%2≠0),if_pos (by omega : (18*n-10)%2=0)]
  omega
theorem cycle (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (m t : Nat) (P : 5≤t) :
    C (8^m*t-5) ↔ C (9^m*t-5) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have N : 0<8^m*t := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc]
    obtain ⟨A,B,D⟩:=cycleStep (8^m*t) N
    have I1:=I (8*(8^m*t)-5)
    have I2:=I (12*(8^m*t)-7)
    have I3:=I (18*(8^m*t)-10)
    rw [A] at I1
    rw [B] at I2
    rw [D] at I3
    have E : 9*(8^m*t)=8^m*(9*t) := by ac_rfl
    rw [E] at I3
    have R:=ih (9*t) (by omega)
    have Q : 9^m*(9*t)=9^(m+1)*t := by rw [←Nat.mul_assoc,Nat.pow_succ]
    rw [Q] at R
    exact I1.symm.trans (I2.symm.trans (I3.symm.trans R))
end MinYRecRupture
