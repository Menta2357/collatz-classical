import HigherSignedPilotUnion
namespace AffineTrace
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205ExteriorBase (Anchors)
set_option maxHeartbeats 150000000

def go : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, d => some (a,d)
  | n+1, a, d =>
    if d%2=0 then
      if a%2=0 then go n (a/2) (d/2)
      else go n ((3*a+1)/2) (3*(d/2))
    else none

private theorem F_even (a d t : Nat) (hd : d%2=0) (ha : a%2=0) :
    TerrasClock.orbit (a+d*t) 1 = a/2+(d/2)*t := by
  have E : d*t=2*((d/2)*t) := by
    conv => lhs; rw [show d=2*(d/2) by omega]
    rw [Nat.mul_assoc]
  simp only [TerrasClock.orbit, TerrasClock.shortcut]
  rw [E]
  rw [if_neg (show (a+2*(d/2*t))%2≠1 by omega)]
  omega

private theorem F_odd (a d t : Nat) (hd : d%2=0) (ha : a%2≠0) :
    TerrasClock.orbit (a+d*t) 1 = (3*a+1)/2+3*(d/2)*t := by
  have E : d*t=2*((d/2)*t) := by
    conv => lhs; rw [show d=2*(d/2) by omega]
    rw [Nat.mul_assoc]
  simp only [TerrasClock.orbit, TerrasClock.shortcut]
  rw [E]
  rw [if_pos (show (a+2*(d/2*t))%2=1 by omega)]
  rw [Nat.mul_assoc]
  omega

theorem sound (n a d b e : Nat) (h : go n a d=some (b,e)) (t : Nat) :
    TerrasClock.orbit (a+d*t) n=b+e*t := by
  induction n generalizing a d with
  | zero =>
    simp [go] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    simp only [go] at h
    split at h
    next hd =>
      split at h
      next ha =>
        rw [show n+1=1+n by omega,TerrasClock.orbit_add,F_even a d t hd ha]
        exact ih _ _ h
      next ha =>
        rw [show n+1=1+n by omega,TerrasClock.orbit_add,F_odd a d t hd ha]
        exact ih _ _ h
    next => contradiction

structure Row where
  a : Nat
  d : Nat
  b : Nat
  e : Nat
  k : Nat

def ok (r : Row) : Bool :=
  decide (go r.k (3*r.a+2) (3*r.d)=some (3*r.b+2,3*r.e)) &&
  decide (go r.k (27*r.a+20) (27*r.d)=some (27*r.b+20,27*r.e)) &&
  GapSeven205PeriodicPay.good r.a r.d r.b r.e

theorem pay (r : Row) (hr : ok r=true) (anc : Anchors) (t : Nat) :
    Transfer (r.a+r.d*t) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨hx,hy⟩,hp⟩ := hr
  have L : TerrasClock.orbit (X (r.a+r.d*t)) r.k=X (r.b+r.e*t) := by
    unfold X
    simp only [Nat.mul_add,Nat.mul_assoc]
    rw [Nat.add_right_comm (3*r.a),Nat.add_right_comm (3*r.b)]
    simpa only [Nat.mul_assoc] using (sound _ _ _ _ _ hx t)
  have R : TerrasClock.orbit (Y (r.a+r.d*t)) r.k=Y (r.b+r.e*t) := by
    unfold Y
    simp only [Nat.mul_add,Nat.mul_assoc]
    rw [Nat.add_right_comm (27*r.a),Nat.add_right_comm (27*r.b)]
    simpa only [Nat.mul_assoc] using (sound _ _ _ _ _ hy t)
  intro p
  have q := (converges_shift (X (r.a+r.d*t)) r.k).mpr p
  rw [L] at q
  have u := GapSeven205PeriodicPay.direct anc t hp q
  rw [← R] at u
  exact (converges_shift (Y (r.a+r.d*t)) r.k).mp u
#print axioms pay
end AffineTrace
