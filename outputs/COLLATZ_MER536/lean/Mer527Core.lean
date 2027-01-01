import Mer507Core
namespace Mer527
open TerrasClock Mer498 Mer495
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024


def Stays (x U n : Nat) := ∀ i≤n, x≤orbit U i

theorem physical {x U n : Nat} (hx : 2048≤x) (h : Stays x U n) :
    2048^oddCount U n * 2^n * orbit U n ≤ 6145^oddCount U n * U := by
  induction n with
  | zero => simp [oddCount,orbit]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have low := h n (by omega)
    rw [oddCount,orbit_succ,Nat.pow_succ 2]
    split
    next ho =>
      have step : 2048*(2*shortcut (orbit U n)) ≤ 6145*orbit U n := by
        rw [shortcut_odd ho]
        omega
      rw [Nat.pow_succ 2048,Nat.pow_succ 6145]
      calc
        _ = (2048^oddCount U n * 2^n)*(2048*(2*shortcut (orbit U n))) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ step
        _ = 6145*(2048^oddCount U n * 2^n * orbit U n) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ prev
        _ = _ := by ac_rfl
    next he =>
      rw [Nat.add_zero,← Nat.mul_assoc _ (2^n),Nat.mul_assoc _ 2,shortcut_even (by omega)]
      exact prev


theorem count {N s : Nat} (hn : 2048≤N) (stay : Stays N N s) :
    41*s≤65*oddCount N s := by
  let q := oddCount N s
  have raw : 2048^q*2^s≤6145^q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<N by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (stay s (Nat.le_refl _))) (physical hn stay)
  have e := Nat.le_trans (Nat.pow_le_pow_left raw 41)
    (show (6145^q)^41≤(2^516)^q by
      rw [←Nat.pow_mul,Nat.mul_comm q,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _)
  rw [show 2048=2^11 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul] at e
  have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  change 41*s≤65*q
  omega

theorem alpha {M : Nat} (hm : 24000≤M) : 79*D M≤100*A M := by
  have l : 19*M<12*(p M+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [Nat.pow_mul,Nat.mul_comm 12,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2^19≤3^12) M)
    rw [←Nat.pow_mul,Nat.mul_comm 12 M,Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have lo := Nat.mul_le_mul_left (M-2) (show 19*M≤12*p M+11 by omega)
  rw [Nat.mul_add,Nat.mul_left_comm (M-2) 12,Nat.mul_left_comm (M-2) 19,
    Nat.sub_mul M 2 M] at lo
  have mm := Nat.mul_le_mul_right M hm
  unfold D A
  rw [Nat.pow_two]
  omega

theorem rounding {M : Nat} (hm : 24000≤M) (t : Nat) :
    79*t≤100*(Mer495.next M t+1) := by
  have pos := Mer495.positive (show 64≤M by omega)
  have hi : A M*t < (Mer495.next M t+1)*D M :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 79*D M*t := by ac_rfl
    _ ≤ 100*A M*t := Nat.mul_le_mul_right t (alpha hm)
    _ = 100*(A M*t) := Nat.mul_assoc ..
    _ ≤ 100*((Mer495.next M t+1)*D M) := Nat.mul_le_mul_left _ (Nat.le_of_lt hi)
    _ = _ := (Nat.mul_assoc ..).symm

theorem rate {M t q : Nat} (hm : 24000≤M) (h : (M+2)*t≥2*M*q) :
    24000*q≤12001*t := by
  rw [Nat.add_mul,Nat.mul_assoc] at h
  have a := Nat.mul_le_mul_left t hm
  rw [Nat.mul_comm t M,Nat.mul_comm t 24000] at a
  have b := Nat.mul_le_mul_left 12000 h
  rw [Nat.mul_add,Nat.mul_left_comm 12000 M] at b
  apply Nat.le_of_mul_le_mul_left _ (show 0<M by omega)
  rw [Nat.mul_left_comm M 24000,Nat.mul_left_comm M 12001]
  omega

theorem eliminate {k q a b c e : Nat} (hk : 740≤k) (hq : q≤k)
    (ha : 79*q≤50*(a+1)) (hb : 79*a≤100*(b+1))
    (h : 41*(k+a+b)≤65*(q+c+e)) (hc : 24000*c≤12001*a)
    (he : 24000*e≤12001*b) : False := by
  have low : 14141*q≤5000*(a+b)+13950 := by omega
  have hi : 984000*k+203935*(a+b)≤1560000*q := by omega
  have last : 3844835*k≤2844893250 := by omega
  omega

def Excess (M t x : Nat) := (M+2)*t<2*M*oddCount x t

theorem positive {N M : Nat} (hn : 2048≤N) (stay : ∀ i, N≤orbit N i)
    (hk : 740≤N.log2) (hm : 24000≤M) :
    let h := Mer507.height N
    Excess M (t1 M h) (orbit N N.log2) ∨
    Excess M (t2 M h) (orbit N (N.log2+t1 M h)) := by
  let h := Mer507.height N
  let a := t1 M h
  let b := t2 M h
  have ra := rounding hm h
  have first : 79*oddCount N N.log2≤50*(a+1) := by
    change 79*(2*oddCount N N.log2)≤100*(a+1) at ra
    omega
  have c := count (s:=N.log2+a+b) hn (fun i _ => stay i)
  rw [oddCount_add N (N.log2+a),oddCount_add N N.log2] at c
  change Excess M a _ ∨ Excess M b _
  apply Classical.byContradiction
  intro no
  exact eliminate hk (Mer494.odds N N.log2) first (rounding hm a) c
    (rate hm (Nat.le_of_not_gt (fun e => no (Or.inl e))))
    (rate hm (Nat.le_of_not_gt (fun e => no (Or.inr e))))

end Mer527
