import MER262Books
namespace MER262
open TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem pin (n t e : Nat) (big : 2^60 ≤ n) (ht : t≤21)
    (lo : 3^e*n ≤ 2^t*(orbit n t+1)+2^48)
    (hi : 2^t*(orbit n t+1) ≤ 3^e*n+2^48) :
    3^e*(n+1) ≤ 2^t*orbit n t+2^e ∧ 2^t*(orbit n t+1) ≤ 3^e*(n+2^(t-e)) := by
  obtain ⟨p,hp,L,H⟩ := bounds n t
  have B : 3^p*2^(t-p) ≤ 3^21 := by
    have h := Nat.mul_le_mul_left (3^p) (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) (t-p))
    rw [←Nat.pow_add,Nat.add_sub_of_le hp] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) ht)
  have D := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hp
  have below : 3^p*n ≤ 2^t*(orbit n t+1) := by
    rw [Nat.mul_add,Nat.mul_one] at L
    rw [Nat.mul_add,Nat.mul_one]
    exact (Nat.le_add_right _ _).trans (L.trans (Nat.add_le_add_left D _))
  have above := H
  rw [Nat.mul_add (3^p)] at above
  have R : 3^p=3^e :=
    uniqueFactor (u:=n) (e:=2^50) (by omega) (by omega) (by omega)
  have eq := Nat.pow_right_injective (by decide : 2≤(3:Nat)) R
  subst e
  exact ⟨L,H⟩

theorem oneExtra {q m : Nat} (_hq : q≤5) (hm : m≤5) (rate : (2:Nat)^m<3^q) : m≤q+1 := by
  by_cases hq3 : q≤3
  · have A : (3:Nat)^q≤2^(q+2) := by
      have H : ∀ a : Fin 4, (3:Nat)^a.val ≤ 2^(a.val+2) := by decide
      exact H ⟨q,by omega⟩
    by_contra h
    have B := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show q+2≤m by omega)
    omega
  · omega

theorem inverseImpossible (K q m c y Z : Nat)
    (big : 2^60≤K) (hq : 1≤q) (hq' : q≤5) (hm : m≤5) (hc : c≤265)
    (rate : (2:Nat)^m<3^q) (hy : y≤16)
    (book : Z=9*(3^q*K)+9*c+7*2^m)
    (X : 2^(4+m)*orbit (3*K+2) (4+m)=Z)
    (Y : 2^(y+m)*(orbit (27*K+20) (y+m)+1)=3^y*(3*Z)) : False := by
  have a := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) hq'
  have b := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hm
  have d := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 4+m≤9 by omega)
  have ex : 3^(q+1)*(3*K+2)=9*(3^q*K)+6*3^q := by rw [Nat.pow_succ]; ring
  have sx : 2^(4+m)*(orbit (3*K+2) (4+m)+1)=Z+2^(4+m) := by
    rw [Nat.mul_add,Nat.mul_one,X]
  have dl : 0 < (2:Nat)^(4+m) := Nat.pow_pos (by decide)
  have L := (pin (3*K+2) (4+m) (q+1) (by omega) (by omega) (by rw [ex,sx]; omega) (by rw [ex,sx]; omega)).1
  have el : 3^(q+1)*(3*K+2+1)=9*(3^q*K)+9*3^q := by rw [Nat.pow_succ]; ring
  rw [el,X,Nat.pow_succ 2] at L
  have ey : 3^(y+q)*(27*K+20)=3^y*(27*(3^q*K)+20*3^q) := by
    rw [Nat.pow_add]; ring
  have diff : 27*(3^q*K)+20*3^q ≤ 3*Z+10000 := by omega
  have diff' : 3*Z ≤ 27*(3^q*K)+20*3^q+10000 := by omega
  have eY := Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_right (by decide : 0<(3:Nat)) hy)
  have A := Nat.mul_le_mul_left (3^y) diff
  have B := Nat.mul_le_mul_left (3^y) diff'
  rw [Nat.mul_add (3^y) (3*Z)] at A
  rw [Nat.mul_add (3^y) (27*(3^q*K)+20*3^q)] at B
  have H := (pin (27*K+20) (y+m) (y+q) (by omega) (by omega)
    (by rw [Y,ey]; omega) (by rw [Y,ey]; omega)).2
  rw [Y,Nat.pow_add,Nat.mul_assoc] at H
  have H' := Nat.le_of_mul_le_mul_left H (Nat.pow_pos (by decide : 0<(3:Nat)))
  have gap := oneExtra hq' hm rate
  have tiny : 2^(y+m-(y+q))≤2 := Nat.pow_le_pow_right (n:=2) (j:=1) (by decide) (by omega)
  have H2 := H'.trans (Nat.mul_le_mul_left (3^q) (Nat.add_le_add_left tiny (27*K+20)))
  have he : 3^q*(27*K+20+2)=27*(3^q*K)+22*3^q := by ring
  rw [he] at H2
  have strict : 6*2^q<5*3^q := by
    have R : ∀ a : Fin 6, 1≤a.val → 6*2^a.val<5*3^a.val := by decide
    exact R ⟨q,by omega⟩ hq
  omega
end MER262

