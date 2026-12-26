import Shadow17Books
namespace Shadow17CRT
open DyadicAffineExact
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def u0 (k : Nat) := 64*41^k
def v0 (k J w c : Nat) := solve (M (w+1)) ((inv3 (w+1))^(J+4)) (3^J*u0 k) (c+2^w)
def chosen (k J w c extra : Nat) := u0 k+81*(v0 k J w c+M (w+1)*(extra+18))

theorem inv2 (k : Nat) : (2^k*41^k)%81=1 := by
  rw [←Nat.mul_pow,Nat.pow_mod,show (2*41)%81=1 by decide,Nat.one_pow]

theorem mod81 (k J w c extra : Nat) : (2^k*chosen k J w c extra)%81=64 := by
  unfold chosen u0
  rw [Nat.mul_add,show 2^k*(81*(v0 k J w c+M (w+1)*(extra+18)))=
    81*(2^k*(v0 k J w c+M (w+1)*(extra+18))) by ac_rfl,Nat.add_mul_mod_self_left,
    show 2^k*(64*41^k)=64*(2^k*41^k) by ac_rfl,Nat.mul_mod,inv2]

theorem large (k J w c extra : Nat) : 18+extra≤chosen k J w c extra := by
  have H := Nat.mul_le_mul_right (extra+18) (show 1≤M (w+1) by unfold M;exact Nat.pow_pos (by decide))
  simp only [Nat.one_mul] at H
  unfold chosen
  omega

theorem shadowMod (k J w c extra : Nat) :
    (3^J*chosen k J w c extra)%M (w+1)=(c+2^w)%M (w+1) := by
  have H := solvePow (w+1) (J+4) (3^J*u0 k) (c+2^w) (by omega)
  change (3^J*u0 k+3^(J+4)*v0 k J w c)%M (w+1)=(c+2^w)%M (w+1) at H
  unfold chosen
  rw [Nat.mul_add,show 3^J*(81*(v0 k J w c+M (w+1)*(extra+18)))=
    3^(J+4)*(v0 k J w c+M (w+1)*(extra+18)) by rw [Nat.pow_add,show (3:Nat)^4=81 by decide,Nat.mul_assoc],
    Nat.mul_add,←Nat.add_assoc,show 3^(J+4)*(M (w+1)*(extra+18))=
    M (w+1)*(3^(J+4)*(extra+18)) by ac_rfl,Nat.add_mul_mod_self_left]
  exact H

theorem index (k J w c extra : Nat) (hk : 11≤k) :
    ∃ t, extra≤t ∧ 27*(2881+6144*t)+37=2^k*chosen k J w c extra := by
  let z := 2^(k-11)*chosen k J w c extra
  have E : 2^k*chosen k J w c extra=2048*z := by
    unfold z
    have K : (2:Nat)^k=2048*2^(k-11) := by
      calc
        (2:Nat)^k=2^(11+(k-11)) := by rw [show 11+(k-11)=k by omega]
        _=2048*2^(k-11) := by rw [Nat.pow_add,show (2:Nat)^11=2048 by decide]
    rw [K,Nat.mul_assoc]
  have H := mod81 k J w c extra
  rw [E,Nat.mul_mod] at H
  change (23*(z%81))%81=64 at H
  have r : z%81=38 := by omega
  have big : 81*extra≤z := by
    have H := Nat.mul_le_mul_right (extra+18) (show 1≤M (w+1) by unfold M;exact Nat.pow_pos (by decide))
    simp only [Nat.one_mul] at H
    have U : 81*(extra+18)≤chosen k J w c extra := by unfold chosen;omega
    have V := Nat.mul_le_mul_right (chosen k J w c extra) (show 1≤(2:Nat)^(k-11) by exact Nat.pow_pos (by decide))
    simp only [Nat.one_mul] at V
    exact Nat.le_trans (by omega) (Nat.le_trans U V)
  refine ⟨z/81,by omega,?_⟩
  rw [E]
  omega

theorem terminal (k J w c extra : Nat) (hc : c≤91) (hJ : 2≤J) :
    ∃ y, 0<y ∧ y%2=1 ∧ 3^J*chosen k J w c extra=c+2^w*y := by
  let n := 3^J*chosen k J w c extra
  let a := 2^w
  let m := M (w+1)
  have ap : 0<a := Nat.pow_pos (by decide)
  have hm : m=2*a := by unfold m M a;rw [Nat.pow_succ']
  have D : c≤n := by
    have H : 18≤chosen k J w c extra := by have Z:=large k J w c extra;omega
    have V := Nat.pow_le_pow_right (by decide : 0<3) hJ
    have W := Nat.mul_le_mul_right (chosen k J w c extra) V
    change 9*chosen k J w c extra≤n at W
    omega
  let z := n-c
  have nz : n=c+z := by unfold z;omega
  have H : n%m=(c+a)%m := shadowMod k J w c extra
  rw [nz,Nat.add_mod c z m,Nat.add_mod c a m,Nat.mod_eq_of_lt (by omega : a<m)] at H
  have R : z%m=a := by
    have R1 := Nat.mod_lt c (by omega : 0<m)
    have R2 := Nat.mod_lt z (by omega : 0<m)
    by_cases h1 : c%m+z%m<m
    · rw [Nat.mod_eq_of_lt h1] at H
      by_cases h2 : c%m+a<m
      · rw [Nat.mod_eq_of_lt h2] at H
        omega
      · have E : c%m+a=m+(c%m+a-m) := by omega
        rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : c%m+a-m<m)] at H
        omega
    · have E : c%m+z%m=m+(c%m+z%m-m) := by omega
      rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : c%m+z%m-m<m)] at H
      by_cases h2 : c%m+a<m
      · rw [Nat.mod_eq_of_lt h2] at H
        omega
      · have E' : c%m+a=m+(c%m+a-m) := by omega
        rw [E',Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : c%m+a-m<m)] at H
        omega
  let y := 2*(z/m)+1
  have Q := Nat.div_add_mod z m
  rw [R] at Q
  refine ⟨y,by unfold y;omega,by unfold y;omega,?_⟩
  change n=c+2^w*y
  rw [nz]
  have F : a*y=z := by unfold y;rw [Nat.mul_add,Nat.mul_one,show a*(2*(z/m))=2*a*(z/m) by ac_rfl,←hm];omega
  change c+z=c+a*y
  rw [F]
end Shadow17CRT
