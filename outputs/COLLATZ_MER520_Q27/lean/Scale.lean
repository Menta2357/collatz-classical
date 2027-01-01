import MemoryPeriod
namespace MCycle
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Each binary digit involves one upward rounding after squaring. -/
def upper (s P Q R : Nat) : Nat → Nat → Nat → Nat
 | 0, _, _ => s
 | n+1, a, d => (upper s P Q R n (a/2) (d/2))^2 * P^(a%2) /
      (s*(Q^(a%2)*R^(d%2)))+1

private theorem scaleStep {s x y b c u : Nat} (hs : 0<s) (hc : 0<c)
    (ih : s*x ≤ u*y) :
    s*(x^2*b) ≤ (u^2*b/(s*c)+1)*(y^2*c) := by
  let z := u^2*b/(s*c)+1
  have hr : u^2*b ≤ z*(s*c) :=
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hs hc)).mp
      (Nat.lt_succ_self _))
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    _ = (s*x)^2*b := by rw [Nat.pow_two,Nat.pow_two]; ac_rfl
    _ ≤ (u*y)^2*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ih 2)
    _ = u^2*b*y^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ z*(s*c)*y^2 := Nat.mul_le_mul_right _ hr
    _ = s*(z*(y^2*c)) := by ac_rfl

private theorem splitPow (x n : Nat) : x^n=(x^(n/2))^2*x^(n%2) := by
  rw [←Nat.pow_mul,←Nat.pow_add,show n/2*2+n%2=n by omega]

theorem upper_sound {s P Q R n a d : Nat} (hs : 0<s) (hq : 0<Q) (hr : 0<R)
    (ha : a<2^n) (hd : d<2^n) :
    s*P^a ≤ upper s P Q R n a d * (Q^a * R^d) := by
  induction n generalizing a d with
  | zero =>
    rw [show a=0 by omega,show d=0 by omega]
    simp [upper]
  | succ n ih =>
    rw [Nat.pow_succ] at ha hd
    have old := ih (a:=a/2) (d:=d/2) (by omega) (by omega)
    have h := scaleStep (b:=P^(a%2)) hs
      (Nat.mul_pos (Nat.pow_pos (n:=a%2) hq) (Nat.pow_pos (n:=d%2) hr)) old
    have split : Q^a * R^d = (Q^(a/2)*R^(d/2))^2*(Q^(a%2)*R^(d%2)) := by
      rw [splitPow Q a,splitPow R d,Nat.mul_pow]; ac_rfl
    rw [split,splitPow P a,upper]
    exact h

theorem strict {s P Q R n a d : Nat} (hs : 0<s) (hq : 0<Q) (hr : 0<R)
    (ha : a<2^n) (hd : d<2^n) (ok : upper s P Q R n a d < s) :
    P^a < Q^a * R^d :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (upper_sound hs hq hr ha hd)
    (Nat.mul_lt_mul_of_pos_right ok (Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hr))))

theorem plain {s P R n a d : Nat} (hs : 0<s) (hr : 0<R)
    (ha : a<2^n) (hd : d<2^n) (ok : upper s P 1 R n a d < s) :
    P^a < R^d := by
  have h := strict hs (by decide : 0<1) hr ha hd ok
  rwa [Nat.one_pow,Nat.one_mul] at h

end MCycle
