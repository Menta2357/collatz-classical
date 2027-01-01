import K2Mer291
namespace Mer297
open TerrasClock
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def pass (m a : Nat) : Bool :=
  let r := oddCount (3*a+2) (4+m)
  decide (2^m < 3^(r-1) → (16*orbit (3*a+2) (4+m))%3^min (r+1) 4 ≠ 196%3^min (r+1) 4)

theorem table : [1,2,3,4,5].all (fun m => (List.range (2^(4+m))).all (pass m)) = true := by
  decide +kernel

theorem veto (x k p m c : Nat) (big : 2^100 ≤ x) (tr : x%27=21)
    (hp : p≤5) (lo : 1≤m) (hi : m≤5) (hc : c≤265)
    (rate : 2^m<3^p) (eq : 3^p*k+c=2^m*x)
    (hit : 16*orbit (3*k+2) (4+m)=9*x+7) : False := by
  let L := 4+m
  let a := k%2^L
  let u := k/2^L
  let r := oddCount (3*a+2) L
  let y := orbit (3*a+2) L
  have pm : 2^m≤32 := Nat.pow_le_pow_right (by decide) hi
  have pp : 3^p≤243 := Nat.pow_le_pow_right (by decide) hp
  have al : a<2^L := Nat.mod_lt _ (by apply Nat.pow_pos; decide)
  have pl : 2^L≤512 := Nat.pow_le_pow_right (by decide) (show L≤9 by unfold L; omega)
  have kk : k=a+2^L*u := (Nat.mod_add_div k (2^L)).symm
  have kl : 2^90≤k := by
    have H := Nat.mul_le_mul_right k pp
    have D := Nat.mul_le_mul_right x (Nat.one_le_pow m 2 (by decide))
    omega
  have yl : y≤3^9*(3*a+3) := by
    have H := MER262.tailBound (3*a+2) L
    have H' := Nat.mul_le_mul_right (3*a+2+1) (Nat.pow_le_pow_right (by decide : 0<3) (show L≤9 by unfold L; omega))
    have D := Nat.mul_le_mul_right (y+1) (Nat.one_le_pow L 2 (by decide))
    change 2^L*(y+1)≤_ at H
    omega
  have lift : orbit (3*k+2) (4+m)=y+3^r*(3*u) := by
    rw [show 3*k+2=3*a+2+2^L*(3*u) by rw [kk]; ring]
    exact Power261.liftOrbit _ _ _
  have book : 3^(r+1)*(2^L*u)+2^m*(16*y)=
      3^(p+2)*(2^L*u)+9*(3^p*a+c)+7*2^m := by
    calc
      _ = 2^m*(16*orbit (3*k+2) (4+m)) := by
        rw [lift, Nat.pow_succ]; unfold L; rw [Nat.pow_add]; ring
      _ = 9*(3^p*k+c)+7*2^m := by rw [hit,eq]; ring
      _ = _ := by rw [kk,Nat.pow_add]; ring
  have factor : 3^(r+1)=3^(p+2) := by
    have b1 := Nat.mul_le_mul_left (16*y) pm
    have b2 := Nat.mul_le_mul_right a pp
    rw [Nat.mul_comm (16*y)] at b1
    apply MER262.uniqueFactor (u:=2^L*u) (e:=2^50) <;> omega
  have rp := Nat.pow_right_injective (by decide : 2≤(3:Nat)) factor
  have W := List.all_eq_true.mp table m (by simp; omega)
  have V := of_decide_eq_true (show decide (2^m < 3^(r-1) →
      (16*y)%3^min (r+1) 4 ≠ 196%3^min (r+1) 4)=true from
        List.all_eq_true.mp W a (List.mem_range.mpr al))
  apply V (by rw [show r-1=p by omega]; exact rate)
  have dvd : 3^min (r+1) 4 ∣ 9*(x/27)*27 :=
    dvd_trans (Nat.pow_dvd_pow 3 (min_le_right (r+1) 4))
      (show 3^4 ∣ 9*(x/27)*27 from ⟨3*(x/27),by ring⟩)
  have dd : 3^min (r+1) 4 ∣ 16*(3^r*(3*u)) :=
    dvd_trans (Nat.pow_dvd_pow 3 (min_le_left (r+1) 4))
      ⟨16*u,by rw [Nat.pow_succ]; ring⟩
  have H := congrArg (fun z => z%3^min (r+1) 4) hit
  rw [lift,Nat.mul_add,show 9*x+7=196+9*(x/27)*27 by omega] at H
  simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.mod_eq_zero_of_dvd dd,
    Nat.add_zero, Nat.mod_mod] using H
end Mer297
