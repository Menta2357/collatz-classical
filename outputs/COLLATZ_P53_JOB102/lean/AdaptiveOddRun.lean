import Lean
namespace AdaptiveOddRun

def F (n : Nat) : Nat := if n%2=1 then (3*n+1)/2 else n/2
def orbit (n : Nat) : Nat → Nat
| 0 => n
| k+1 => orbit (F n) k
theorem add (n h k : Nat) : orbit n (h+k)=orbit (orbit n h) k := by
  induction h generalizing n with
  | zero => simp [orbit]
  | succ h ih =>
    rw [show h+1+k=(h+k)+1 by omega]
    exact ih (F n)
theorem oddStep (m : Nat) (hm : 0<m) : F (2*m-1)=3*m-1 := by
  unfold F
  rw [if_pos (by omega)]
  omega
theorem oddRun (h c : Nat) (hc : 0<c) :
    orbit (2^h*c-1) h=3^h*c-1 := by
  induction h generalizing c with
  | zero => simp [orbit]
  | succ h ih =>
    have E : 2^(h+1)*c=2*(2^h*c) := by rw [Nat.pow_succ];ac_rfl
    have H : 0<2^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
    rw [E]
    change orbit (F (2*(2^h*c)-1)) h=3^(h+1)*c-1
    rw [oddStep _ H,show 3*(2^h*c)=2^h*(3*c) by ac_rfl,ih (3*c) (by omega)]
    rw [Nat.pow_succ,Nat.mul_assoc]

theorem evenRun (k q : Nat) : orbit (2^k*q) k=q := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [show 2^(k+1)*q=2*(2^k*q) by rw [Nat.pow_succ];ac_rfl]
    change orbit (F (2*(2^k*q))) k=q
    unfold F
    rw [if_neg (by omega),show 2*(2^k*q)/2=2^k*q by omega]
    exact ih

def J (h u : Nat) := 3*(3^h*u-1)/4

theorem terminal2 (c : Nat) (hc : c%4=1) :
    orbit (27*c-1) 2=27*(3*(c-1)/4)+20 := by
  have E : c=1+4*(c/4) := by omega
  let s := c/4
  change c=1+4*s at E
  have e0 : 27*c-1=26+108*s := by rw [E];omega
  have e1 : F (26+108*s)=13+54*s := by unfold F;rw [if_neg (by omega)];omega
  have e2 : F (13+54*s)=20+81*s := by unfold F;rw [if_pos (by omega)];omega
  rw [e0]
  change F (F (26+108*s))=27*(3*(c-1)/4)+20
  rw [e1,e2,E]
  omega

-- For every h (not a bounded clock), factor v-2=2^h*u.
-- This certifies the right source only; left admission/transfer remains an obligation.
theorem right (h u : Nat) (hu : 0<u) (phase : 3^h*u%4=1) :
    orbit (27*(2+2^h*u)-55) (h+2)=27*J h u+20 := by
  have E : 27*(2+2^h*u)-55=2^h*(27*u)-1 := by
    rw [Nat.mul_add,show 27*(2^h*u)=2^h*(27*u) by ac_rfl]
    omega
  rw [E,add,oddRun h (27*u) (by omega),show 3^h*(27*u)=27*(3^h*u) by ac_rfl]
  exact terminal2 (3^h*u) phase

theorem leftH2 (u : Nat) (phase : 3^2*u%4=1) :
    27*(2+2^2*u)-1=16*J 2 u+65 := by
  unfold J
  change 9*u%4=1 at phase
  omega

theorem rightAfterEvenRun (h u k q : Nat) (hu : 0<u)
    (factor : 27*(3^h*u)-1=2^k*q) (phase : q%54=13) :
    orbit (27*(2+2^h*u)-55) (h+k+1)=27*(3*(q/54))+20 := by
  have E : 27*(2+2^h*u)-55=2^h*(27*u)-1 := by
    rw [Nat.mul_add,show 27*(2^h*u)=2^h*(27*u) by ac_rfl]
    omega
  rw [E,show h+k+1=h+(k+1) by omega,add,oddRun h (27*u) (by omega),
    show 3^h*(27*u)=27*(3^h*u) by ac_rfl,factor,add,evenRun]
  change F q=27*(3*(q/54))+20
  unfold F
  rw [if_pos (by omega)]
  omega
#print axioms right
#print axioms leftH2
#print axioms rightAfterEvenRun
end AdaptiveOddRun
