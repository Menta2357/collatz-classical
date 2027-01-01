import Mer471
namespace Mer493

theorem reverseBern (x n : Nat) (hn : n≤x) :
    (x-n)*x^n ≤ x*(x-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (x-(n+1))*x ≤ (x-n)*(x-1) := by
      rw [show x-(n+1)=x-n-1 by omega, Nat.sub_mul, Nat.mul_sub,
        Nat.one_mul,Nat.mul_one]
      omega
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc x ((x-1)^n)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (x-1) (ih (by omega)))
    rw [← Nat.mul_assoc,Nat.mul_right_comm,Nat.mul_right_comm (x-n)]
    exact Nat.mul_le_mul_right _ step

def C (M : Nat) := (M+1)^(M+2)*(M-1)^(M-2)
def W (M t q : Nat) := (M+1)^q*(M-1)^(t-q)

theorem block (M : Nat) (hm : 2≤M) :
    M^(2*M)*(M+1)^2 ≤ C M*M^2 := by
  have prod : M^2-1=(M+1)*(M-1) := by
    rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left M (show 1≤M by omega)
    rw [Nat.mul_one] at this
    omega
  have h : (M-1)^2 ≤ M^2-M := by
    rw [Nat.pow_two,Nat.pow_two,← Nat.mul_sub_one]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : M≤M^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_left M (show 1≤M by omega)
  have r := Nat.le_trans (Nat.mul_le_mul_right _ h) (reverseBern (M^2) M hh)
  rw [prod,Nat.mul_pow,← Nat.pow_mul] at r
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<M-1 by omega) (n:=2))
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ r)
  apply Nat.le_of_eq
  unfold C
  rw [Nat.pow_add,show (M-1)^2*((M+1)^M*(M+1)^2*(M-1)^(M-2)*M^2) =
    ((M-1)^(M-2)*(M-1)^2)*((M+1)^M*(M+1)^2*M^2) by ac_rfl,
    ← Nat.pow_add, Nat.sub_add_cancel hm]
  ac_rfl

theorem transfer (M t q : Nat) (hm : 2≤M) (hq : q≤t) (tilt : (M+2)*t≤2*M*q) :
    C M^t ≤ W M t q^(2*M) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le tilt
  have s : (M-2)*t = (t-q)*(2*M)+d := by
    have mono := Nat.mul_le_mul_right M hq
    rw [Nat.mul_comm q,Nat.mul_comm t] at mono
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm t,Nat.mul_comm q]
    rw [Nat.add_mul] at hd
    rw [Nat.mul_assoc 2 M q] at hd
    rw [Nat.mul_assoc 2 M t,Nat.mul_assoc 2 M q]
    omega
  unfold C W
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    ← Nat.pow_mul, Nat.mul_comm q (2*M),hd,s,Nat.pow_add (M+1),Nat.pow_add (M-1),
    Nat.mul_right_comm ((M+1)^((M+2)*t)) ((M+1)^d),← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem price (M t q v : Nat) (hm : 2≤M) (hq : q≤t)
    (tilt : (M+2)*t≤2*M*q) (budget : M^2*v≤t) :
    2^v*M^t ≤ W M t q := by
  have pos : 0<M := by omega
  have r := Mer471.ratio M 1 M (M*v) t pos (by simp)
    (by rw [← Nat.mul_assoc,← Nat.pow_two]; exact budget)
  have sq : (2^v)^(2*M)*(M^2)^t ≤ ((M+1)^2)^t := by
    have rr := Nat.pow_le_pow_left r 2
    rw [Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul M, ← Nat.pow_mul (M+1)] at rr
    rw [← Nat.pow_mul 2, ← Nat.pow_mul M, ← Nat.pow_mul (M+1),
      show v*(2*M)=M*v*2 by ac_rfl,Nat.mul_comm 2 t]
    exact rr
  apply Nat.le_of_not_gt
  intro g
  apply Nat.not_lt_of_ge _ (Nat.pow_lt_pow_left g (show 2*M≠0 by omega))
  change (2^v*M^t)^(2*M) ≤ W M t q^(2*M)
  apply Nat.le_trans _ (transfer M t q hm hq tilt)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos pos (n:=2)) (n:=t))
  rw [Nat.mul_pow, ← Nat.pow_mul M t, Nat.mul_comm t (2*M),Nat.pow_mul M (2*M),
    Nat.mul_comm ((2^v)^(2*M)), Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ sq)
  rw [← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (block M hm) _

end Mer493
