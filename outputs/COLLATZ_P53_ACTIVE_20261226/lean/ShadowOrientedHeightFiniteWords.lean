import ShadowOrientedHeightPeriodModes
namespace ShadowOrientedHeightFiniteWords
open ShadowOrientedHeightPeriod
set_option maxHeartbeats 1500000

/-- Binary lifting of a congruence with odd slope. -/
theorem liftOdd (p a b : Nat) (odd : p%2=1) :
    ∀ k, ∃ t, (a+p*t)%2^k=b%2^k := by
  intro k
  induction k with
  | zero => exact ⟨0,by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    let m := 2^k
    let x := a+p*t
    have mp : 0<m := Nat.pow_pos (by decide)
    have H : x%m=b%m := ht
    by_cases qeq : x/m%2=b/m%2
    · refine ⟨t,?_⟩
      change x%2^(k+1)=b%2^(k+1)
      rw [Nat.pow_succ,Nat.mod_mul,Nat.mod_mul]
      change x%m+m*(x/m%2)=b%m+m*(b/m%2)
      rw [H,qeq]
    · refine ⟨t+m,?_⟩
      have E : a+p*(t+m)=x+p*m := by unfold x; rw [Nat.mul_add]; omega
      have M : (x+p*m)%m=x%m := by
        rw [Nat.add_comm,Nat.mul_add_mod']
      have D : (x+p*m)/m=x/m+p := Nat.add_mul_div_right x p mp
      have T : (x/m+p)%2=b/m%2 := by rw [Nat.add_mod,odd]; omega
      rw [E,Nat.pow_succ,Nat.mod_mul,Nat.mod_mul]
      change (x+p*m)%m+m*((x+p*m)/m%2)=b%m+m*(b/m%2)
      rw [M,D,H,T]

theorem one {e p A R : Nat} (ep : 0<e) (po : p%2=1)
    (ao : A%2=1) (ro : R%2=1) :
    ∃ t d, d%2=1 ∧ ∀ z,
      Holds ⟨e,p,1⟩ (A+2*R*(t+2^e*z)) (d+2*(p*R)*z) := by
  let q := 2^(e-1)
  have E : 2^e=2*q := by
    calc
      2^e = 2^(e-1+1) := congrArg (fun k : Nat => 2^k) (by omega)
      _ = 2*q := by unfold q; rw [Nat.pow_succ]; ac_rfl
  have P : (p*R)%2=1 := by rw [Nat.mul_mod,po,ro]
  have PA : (p*A+1)%2=0 := by
    rw [Nat.add_mod,Nat.mul_mod,po,ao]
  let a := (p*A+1)/2
  have AA : 2*a=p*A+1 := by unfold a; omega
  obtain ⟨t,ht⟩ := liftOdd (p*R) a q P e
  have qlt : q<2^e := by rw [E]; have : 0<q := Nat.pow_pos (by decide); omega
  rw [Nat.mod_eq_of_lt qlt] at ht
  let x := a+p*R*t
  have X : x%2^e=q := ht
  let d := 1+2*(x/2^e)
  have DX : x=q+2^e*(x/2^e) := by
    have H := Nat.mod_add_div x (2^e)
    rw [X] at H
    exact H.symm
  have EQ : q*d=x := by
    unfold d
    rw [Nat.mul_add,Nat.mul_one,show q*(2*(x/2^e))=2*q*(x/2^e) by ac_rfl,← E]
    exact DX.symm
  have H0 : 2^e*d=p*(A+2*R*t)+1 := by
    calc
      _ = 2*(q*d) := by rw [E]; ac_rfl
      _ = 2*x := by rw [EQ]
      _ = _ := by
        unfold x
        rw [Nat.mul_add, AA,Nat.mul_add]
        ac_rfl
  refine ⟨t,d,by unfold d; omega,?_⟩
  intro z
  change 2^e*(d+2*(p*R)*z)=p*(A+2*R*(t+2^e*z))+1
  rw [Nat.mul_add, H0]
  simp only [Nat.mul_add]
  ac_rfl

def OddExec : List Book → Nat → Nat → Prop
  | [],c,d => c=d ∧ c%2=1
  | w::ws,c,d => c%2=1 ∧ ∃ v, Holds w c v ∧ OddExec ws v d

def OK (w : Book) : Prop := 0<w.e ∧ w.p%2=1 ∧ w.b=1

/-- Every finite word of odd multipliers and positive dyadic exponents
    with additive 1 has a whole positive odd-input affine cylinder. -/
theorem finiteCylinder : ∀ ws : List Book, (∀ w∈ws, OK w) → ∀ A R,
    A%2=1 → R%2=1 →
    ∃ t K C S, 0<K ∧ C%2=1 ∧ S%2=1 ∧
      ∀ z, OddExec ws (A+2*R*(t+K*z)) (C+2*S*z) := by
  intro ws
  induction ws with
  | nil =>
    intro _ A R ao ro
    refine ⟨0,1,A,R,by decide,ao,ro,?_⟩
    intro z
    constructor
    · simp
    · simp only [Nat.zero_add,Nat.one_mul]
      rw [show 2*R*z=2*(R*z) by ac_rfl]
      omega
  | cons w ws ih =>
    intro hw A R ao ro
    have W := hw w (by simp)
    obtain ⟨e,p,b⟩ := w
    rcases W with ⟨ep,po,b1⟩
    change b=1 at b1
    subst b
    obtain ⟨t,d,dOdd,H⟩ := one ep po ao ro
    have PR : (p*R)%2=1 := by rw [Nat.mul_mod,po,ro]
    obtain ⟨u,K,C,S,kp,co,so,L⟩ := ih (by intro w h; exact hw w (by simp [h])) d (p*R) dOdd PR
    refine ⟨t+2^e*u,2^e*K,C,S,Nat.mul_pos (Nat.pow_pos (by decide)) kp,co,so,?_⟩
    intro z
    have F : t+2^e*u+(2^e*K)*z=t+2^e*(u+K*z) := by rw [Nat.mul_add]; ac_rfl
    rw [F]
    change (A+2*R*(t+2^e*(u+K*z)))%2=1 ∧ ∃ v,
      Holds ⟨e,p,1⟩ (A+2*R*(t+2^e*(u+K*z))) v ∧ OddExec ws v (C+2*S*z)
    refine ⟨?_,d+2*(p*R)*(u+K*z),H (u+K*z),L z⟩
    rw [show 2*R*(t+2^e*(u+K*z))=2*(R*(t+2^e*(u+K*z))) by ac_rfl]
    omega
end ShadowOrientedHeightFiniteWords
