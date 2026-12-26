import ShadowPriorOrderedPair
namespace ShadowFinalArmClockBound
open Phase85Unweighted
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem slope (n a d b e : Nat) (h : AffineTrace.go n a d=some (b,e)) :
    ∃ o≤n, 2^n*e=3^o*d := by
  induction n generalizing a d with
  | zero =>
    simp [AffineTrace.go] at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨0,by omega,by simp⟩
  | succ n ih =>
    simp only [AffineTrace.go] at h
    split at h
    next hd =>
      split at h
      next ha =>
        obtain ⟨o,ho,eq⟩ := ih _ _ h
        refine ⟨o,by omega,?_⟩
        calc
          2^(n+1)*e = 2*(2^n*e) := by rw [Nat.pow_succ]; ac_rfl
          _ = 2*(3^o*(d/2)) := by rw [eq]
          _ = 3^o*(2*(d/2)) := by ac_rfl
          _ = 3^o*d := by rw [show 2*(d/2)=d by omega]
      next ha =>
        obtain ⟨o,ho,eq⟩ := ih _ _ h
        refine ⟨o+1,by omega,?_⟩
        calc
          2^(n+1)*e = 2*(2^n*e) := by rw [Nat.pow_succ]; ac_rfl
          _ = 2*(3^o*(3*(d/2))) := by rw [eq]
          _ = 3^(o+1)*(2*(d/2)) := by rw [Nat.pow_succ]; ac_rfl
          _ = 3^(o+1)*d := by rw [show 2*(d/2)=d by omega]
    next => contradiction

theorem forwardBound (n a d b e v r : Nat) (eq : d=2^v*r) (odd : r%2=1)
    (h : AffineTrace.go n a d=some (b,e)) : n≤v := by
  induction n generalizing a d v r with
  | zero => omega
  | succ n ih =>
    simp only [AffineTrace.go] at h
    split at h
    next hd =>
      cases v with
      | zero => simp at eq; omega
      | succ v =>
        have dd : d/2=2^v*r := by
          rw [eq,Nat.pow_succ,show (2^v*2)*r=2*(2^v*r) by ac_rfl]
          omega
        split at h
        next ha =>
          have hv := ih _ _ v r dd odd h
          omega
        next ha =>
          have dd' : 3*(d/2)=2^v*(3*r) := by rw [dd]; ac_rfl
          have od : (3*r)%2=1 := by omega
          have hv := ih _ _ v (3*r) dd' od h
          omega
    next => contradiction

theorem twoPowNot3 (l : Nat) : 2^l%3≠0 := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    have h : 2^l%3=1 ∨ 2^l%3=2 := by omega
    rcases h with h|h <;> rw [h] <;> decide

theorem productNot3 (l r : Nat) (hr : r%3≠0) : (2^l*r)%3≠0 := by
  have p := twoPowNot3 l
  have h : 2^l%3=1 ∨ 2^l%3=2 := by omega
  have t : r%3=1 ∨ r%3=2 := by omega
  rw [Nat.mul_mod]
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] <;> decide

theorem oddExponentBound (k l o u d D m r : Nat)
    (ed : d=3^m*r) (hr : r%3≠0)
    (eq : 2^l*3^o*d=2^k*3^u*D) : u≤o+m := by
  apply Classical.byContradiction
  intro no
  have h : o+m<u := by omega
  let t := u-(o+m+1)
  have he : u=o+m+1+t := by dsimp [t]; omega
  have E : 3^(o+m)*(2^l*r) = 3^(o+m)*(3*(2^k*3^t*D)) := by
    calc
      _ = 2^l*3^o*d := by rw [ed,Nat.pow_add]; ac_rfl
      _ = 2^k*3^u*D := eq
      _ = _ := by rw [he,Nat.pow_add,Nat.pow_succ]; ac_rfl
  have cancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) : 0<3^(o+m)) E
  have z : (2^l*r)%3=0 := by rw [cancel]; omega
  exact productNot3 l r hr z

theorem inverseBudget (k l o u d D m r : Nat) (hd : 0<d)
    (ed : d=3^m*r) (hr : r%3≠0)
    (eq : 2^l*3^o*d=2^k*3^u*D) (price : 4096*D≤729*d) :
    4096*2^l≤729*3^m*2^k := by
  have hu := oddExponentBound k l o u d D m r ed hr eq
  have le : 3^u≤3^(o+m) := Nat.pow_le_pow_right (by decide) hu
  have h : 3^o*(2^l*d)≤3^o*(2^k*3^m*D) := by
    calc
      _ = 2^l*3^o*d := by ac_rfl
      _ = 2^k*3^u*D := eq
      _ ≤ 2^k*3^(o+m)*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  have q := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide : 0<3))
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    (4096*2^l)*d = 4096*(2^l*d) := by ac_rfl
    _ ≤ 4096*(2^k*3^m*D) := Nat.mul_le_mul_left _ q
    _ = (2^k*3^m)*(4096*D) := by ac_rfl
    _ ≤ (2^k*3^m)*(729*d) := Nat.mul_le_mul_left _ price
    _ = _ := by ac_rfl

theorem sharedSlope (a d b D k l x e : Nat)
    (hx : AffineTrace.go k (27*a+20) (27*d)=some (x,e))
    (hy : AffineTrace.go l (27*b+20) (27*D)=some (x,e)) :
    ∃ o≤k, ∃ u≤l, 2^l*3^o*d=2^k*3^u*D := by
  obtain ⟨o,ho,ox⟩ := slope _ _ _ _ _ hx
  obtain ⟨u,hu,uy⟩ := slope _ _ _ _ _ hy
  refine ⟨o,ho,u,hu,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(27:Nat))
  calc
    _ = 2^l*(3^o*(27*d)) := by ac_rfl
    _ = 2^l*(2^k*e) := by rw [←ox]
    _ = 2^k*(2^l*e) := by ac_rfl
    _ = 2^k*(3^u*(27*D)) := by rw [uy]
    _ = _ := by ac_rfl

theorem finalArmBound (a d b D k l x e v r m s : Nat)
    (hd : 0<d) (ed2 : d=2^v*r) (hr : r%2=1) (ed3 : d=3^m*s) (hs : s%3≠0)
    (hx : AffineTrace.go k (27*a+20) (27*d)=some (x,e))
    (hy : AffineTrace.go l (27*b+20) (27*D)=some (x,e))
    (price : 4096*D≤729*d) :
    k≤v ∧ 4096*2^l≤729*3^m*2^k := by
  have ed : 27*d=2^v*(27*r) := by rw [ed2]; ac_rfl
  have hk := forwardBound _ _ _ _ _ _ _ ed (by omega : (27*r)%2=1) hx
  obtain ⟨o,_,u,_,eq⟩ := sharedSlope _ _ _ _ _ _ _ _ hx hy
  exact ⟨hk,inverseBudget _ _ _ _ _ _ _ _ hd ed3 hs eq price⟩
end ShadowFinalArmClockBound
