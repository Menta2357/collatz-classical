import TerrasClock

namespace Mer273.Rest
open TerrasClock (orbit oddCount shortcut orbit_succ)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

-- Aplicada a Power261.liftOrbit en el módulo de la familia.
def Lift : Prop := ∀ x a k : Nat,
  orbit (x + 2^k*a) k = orbit x k + 3^(oddCount x k)*a

structure Row where
  bad : Nat
  be : Nat
  good : Nat
  ge : Nat
  k : Nat
  n : Nat

def rows : List Row := [
  ⟨2591,0,735,0,10,10⟩, ⟨2096,4,35824,4,16,16⟩, ⟨705,0,5697,0,14,14⟩, ⟨8914,1,210,1,12,12⟩,
  ⟨611,0,419,0,18,18⟩, ⟨1268,2,18676,2,15,15⟩, ⟨47557,0,83845,0,18,18⟩, ⟨5014,1,726,1,10,10⟩,
  ⟨13799,0,3559,0,12,12⟩, ⟨4408,3,14584,3,15,15⟩, ⟨1993,0,10057,0,14,14⟩, ⟨282,1,44634,1,16,16⟩,
  ⟨23787,0,363,0,9,9⟩, ⟨11964,2,29756,2,17,17⟩, ⟨141,0,106829,0,17,17⟩, ⟨20062,1,30,1,7,7⟩,
  ⟨367,0,9711,0,15,15⟩, ⟨6784,7,65472,6,24,24⟩, ⟨13713,0,31569,0,16,16⟩, ⟨1506,1,3362,1,12,12⟩,
  ⟨179,0,499,0,10,10⟩, ⟨196,2,15684,2,16,16⟩, ⟨7573,0,113365,0,25,25⟩, ⟨358,1,998,1,11,11⟩,
  ⟨119,0,439,0,9,9⟩, ⟨72,3,840,3,14,14⟩, ⟨25,0,537,0,10,10⟩, ⟨15146,1,1258,1,18,18⟩,
  ⟨2171,0,59,0,7,7⟩, ⟨716,2,51916,2,16,16⟩, ⟨541,0,157,0,15,15⟩, ⟨2591,0,735,0,10,10⟩,
  ⟨2303,0,1215,0,13,13⟩, ⟨8464,4,112912,4,20,20⟩, ⟨1121,0,35105,0,16,16⟩, ⟨50,1,1074,1,11,11⟩,
  ⟨67,0,4163,0,13,13⟩, ⟨212,2,56276,2,18,18⟩, ⟨229,0,44005,0,16,16⟩, ⟨4342,1,118,1,8,8⟩,
  ⟨4743,0,1799,0,11,11⟩, ⟨1432,3,5208,3,13,13⟩, ⟨4457,0,105,0,11,11⟩, ⟨954,1,3514,1,12,12⟩,
  ⟨2507,0,3851,0,12,12⟩, ⟨27612,2,69596,2,20,20⟩, ⟨5357,0,22317,0,15,15⟩, ⟨13374,1,190,1,8,8⟩,
  ⟨79,0,7759,0,13,13⟩, ⟨1696,5,2528,5,14,14⟩, ⟨4017,0,15921,0,18,18⟩, ⟨2,1,66,1,9,9⟩,
  ⟨211,0,1171,0,12,12⟩, ⟨36,2,420,2,13,13⟩, ⟨2229,0,14773,0,22,22⟩, ⟨134,1,8326,1,14,14⟩,
  ⟨407,0,1879,0,12,12⟩, ⟨808,3,1896,3,12,12⟩, ⟨5881,0,2233,0,12,12⟩, ⟨458,1,45578,1,17,17⟩,
  ⟨5979,0,219,0,8,8⟩, ⟨5356,2,7596,2,16,16⟩, ⟨1469,0,11197,0,17,17⟩, ⟨14,1,782,1,12,12⟩]

def row (r : Nat) : Row := (rows[r]?).getD ⟨0,0,0,0,0,0⟩
def M : Nat := 2^24
def F (x : Nat) := 9*x+2
def small (x y : Nat) : Bool :=
  decide (0<x ∧ F x<M ∧ 0<y ∧ y<M ∧ x≠y ∧ F (shortcut x)≠shortcut y)
def check : Nat → Nat → Nat → Bool
  | 0, x, y => decide ((x=1 ∧ y=2) ∨ (x=2 ∧ y=1))
  | n+1, x, y => small x y && check n (shortcut x) (shortcut y)

def phase (r : Nat) := (31+17*r)%64
def ok (r : Nat) : Bool :=
  let w := row r
  let x := w.good
  let y := F x
  check 44 w.bad (F w.bad) &&
    decide (w.bad < 2^24 ∧ w.be+1≤8 ∧ w.bad%2^(w.be+1)=2^w.be ∧ w.bad%64=phase r ∧
      x < 2^w.k ∧ w.ge+1≤w.k ∧ x%2^(w.ge+1)=2^w.ge ∧ x%64=phase r ∧
      6≤w.k ∧ w.k≤25 ∧ w.n≤w.k ∧ orbit x w.n=orbit y w.n ∧
      oddCount x w.n=oddCount y w.n+2 ∧ orbit y (w.ge+1)%2^(w.k-(w.ge+1))≠0)

theorem verified : (List.range 64).all (fun r => r==31 || ok r) = true := by
  decide +kernel

theorem spec {r : Nat} (hr : r<64) (ne : r≠31) : ok r=true := by
  have h := List.all_eq_true.mp verified r (List.mem_range.mpr hr)
  simpa [ne] using h

private theorem nextCheck {x y d : Nat} (h : check d x y=true) :
    small x y=true ∧ ∃ c, check c (shortcut x) (shortcut y)=true := by
  cases d with
  | zero =>
    rw [check,decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by decide,0,by decide⟩
  | succ d =>
    rw [check,Bool.and_eq_true] at h
    exact ⟨h.1,d,h.2⟩

private theorem trace {x y d : Nat} (h : check d x y=true) (s : Nat) :
    small (orbit x s) (orbit y s)=true := by
  suffices ∃ c, check c (orbit x s) (orbit y s)=true by
    obtain ⟨_,hc⟩ := this
    exact (nextCheck hc).1
  induction s with
  | zero => exact ⟨d,h⟩
  | succ s ih =>
    obtain ⟨_,hc⟩ := ih
    exact (nextCheck hc).2

theorem separated {x y d : Nat} (h : check d x y=true) (s : Nat) :
    0<orbit x s ∧ F (orbit x s)<M ∧ 0<orbit y s ∧ orbit y s<M ∧
    orbit x s≠orbit y s ∧ (0<s → F (orbit x s)≠orbit y s) := by
  have u := trace h s
  rw [small,decide_eq_true_eq] at u
  refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,?_⟩
  cases s with
  | zero => omega
  | succ s =>
    have v := trace h s
    rw [small,decide_eq_true_eq] at v
    exact fun _ => v.2.2.2.2.2

-- Identidad afín con término pequeño y exponente binario aún disponible.
theorem affine (lift : Lift) (x v K i : Nat) (hi : i≤K) :
    orbit (x+2^K*v) i = orbit x i + 2^(K-i)*(3^oddCount x i*v) := by
  rw [show 2^K*v=2^i*(2^(K-i)*v) by
        rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hi],
      lift x (2^(K-i)*v) i,Nat.mul_left_comm]

theorem Fshift (x K v : Nat) : F (x+2^K*v)=F x+2^K*(9*v) := by
  unfold F
  rw [Nat.mul_add,Nat.mul_left_comm 9 (2^K),Nat.add_right_comm]

theorem meet (lift : Lift) {x k n : Nat} (le : n≤k)
    (base : orbit x n=orbit (F x) n) (gap : oddCount x n=oddCount (F x) n+2)
    (v : Nat) : orbit (x+2^k*v) n=orbit (F (x+2^k*v)) n := by
  rw [Fshift,affine lift _ _ _ _ le,affine lift _ _ _ _ le,base,gap,
      Nat.pow_add,Nat.mul_assoc]

private theorem odd3 (p : Nat) : 3^p%2=1 := by
  induction p with
  | zero => decide
  | succ p ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem oddMul {u v : Nat} (a : u%2=1) (b : v%2=1) : u*v%2=1 := by
  rw [Nat.mul_mod,a,b]

private theorem sameExp {i j u v : Nat} (hu : u%2=1) (hv : v%2=1)
    (h : 2^i*u=2^j*v) : i=j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at h
      rw [h,Nat.mul_mod_right] at hu
      contradiction
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at h
      rw [←h,Nat.mul_mod_right] at hv
      contradiction
    | succ j =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^j)] at h
      exact congrArg Nat.succ (ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h))

private theorem decode {a b d i j p z v : Nat}
    (sa : a<M) (sb : b<M) (hi : i≤d) (hj : j≤d) (pos : 0<v)
    (hp : p%2=1) (hz : z%2=1)
    (h : a+M*((2^(d-i)*p)*v)=b+M*((2^(d-j)*z)*v)) :
    a=b ∧ i=j := by
  have r := congrArg (fun w : Nat => w%M) h
  change (a+M*_)%M=(b+M*_)%M at r
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt sa,Nat.mod_eq_of_lt sb] at r
  subst b
  have eq := Nat.eq_of_mul_eq_mul_right pos
    (Nat.eq_of_mul_eq_mul_left (by decide : 0<M) (Nat.add_left_cancel h))
  have ee := sameExp hp hz eq
  exact ⟨rfl,by omega⟩

theorem noPow {b k v : Nat} (rem : b%2^k≠0) (pos : 0<v) (m : Nat) :
    b+2^k*v≠2^m := by
  intro eq
  have l := Nat.le_mul_of_pos_right (2^k) pos
  have le : k≤m := by
    by_cases h : k≤m
    · exact h
    · have lt := Nat.pow_lt_pow_right (by decide : 1<2) (show m<k by omega)
      omega
  have dv := Nat.pow_dvd_pow 2 le
  have zero := Nat.mod_eq_zero_of_dvd dv
  rw [←eq,Nat.add_mul_mod_self_left] at zero
  exact rem zero

theorem nonPower (lift : Lift) {x K i v : Nat} (hi : i≤K)
    (rem : orbit (F x) i%2^(K-i)≠0) (pos : 0<v) (m : Nat) :
    orbit (F (x+2^K*v)) i≠2^m := by
  rw [Fshift,affine lift _ _ _ _ hi]
  exact noPow rem (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) pos)) m

def Blocked (d x : Nat) : Prop :=
  ∀ i j : Nat, i≤d → j≤d →
    orbit x i ≠ orbit (F x) j ∧
    (F (orbit x i) = orbit (F x) j → i=0 ∧ j=0) ∧
    (∀ m : Nat, orbit (F x) j≠2^m)

private theorem unpack (lift : Lift) {d i : Nat} (hi : i≤d) (x v : Nat) :
    orbit (x+2^(24+d)*v) i=orbit x i+M*((2^(d-i)*3^oddCount x i)*v) := by
  rw [affine lift _ _ _ _ (by omega : i≤24+d),show 24+d-i=24+(d-i) by omega,
      Nat.pow_add,Nat.mul_assoc (2^24),Nat.mul_assoc (2^(d-i))]
  rfl

theorem block (lift : Lift) {x c : Nat} (okx : check c x (F x)=true)
    (d v : Nat) (pos : 0<v) : Blocked d (x+2^(24+d)*v) := by
  intro i j hi hj
  have I := separated okx i
  have J := separated okx j
  have si := I.2.1
  have sj := J.2.2.2.1
  rw [Fshift,unpack lift hi,unpack lift hj,
      show 2^(d-j)*3^oddCount (F x) j*(9*v)=
        2^(d-j)*(3^oddCount (F x) j*9)*v by rw [←Nat.mul_assoc,←Nat.mul_assoc]]
  have right := oddMul (odd3 (oddCount (F x) j)) (by decide : 9%2=1)
  refine ⟨?_,?_,?_⟩
  · intro eq
    have sa : orbit x i<M := by unfold F at si; omega
    obtain ⟨e,rfl⟩ := decode sa sj hi hj pos (odd3 _) right eq
    exact I.2.2.2.2.1 e
  · intro eq
    have aff (a b p : Nat) : F (a+M*((b*p)*v))=F a+M*((b*(9*p))*v) := by
      unfold F
      rw [Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm 9 M,
          ←Nat.mul_assoc 9,Nat.mul_left_comm 9 b]
    rw [aff] at eq
    obtain ⟨e,rfl⟩ := decode si sj hi hj pos (oddMul (by decide : 9%2=1) (odd3 _)) right eq
    have h : i=0 := by
      by_cases l : 0<i
      · exact False.elim (I.2.2.2.2.2 l e)
      · omega
    exact ⟨h,h⟩
  · intro m
    have rem : orbit (F x) j%2^24≠0 := by
      change orbit (F x) j%M ≠ 0
      rw [Nat.mod_eq_of_lt sj]
      exact Nat.ne_of_gt J.2.2.1
    apply noPow rem _ m
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))) pos

end Mer273.Rest
