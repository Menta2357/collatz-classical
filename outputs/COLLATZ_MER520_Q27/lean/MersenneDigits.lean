import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MersenneDigits
set_option maxHeartbeats 1500000

def period (b : Nat) := 18*3^b

theorem period_succ (b : Nat) : period (b+1)=3*period b := by
  unfold period
  rw [pow_succ]
  ring

theorem period_exact (b : Nat) :
    ∃ t : Nat, 2^period b=1+3^(b+3)*(1+3*t) := by
  induction b with
  | zero => exact ⟨3236,by decide⟩
  | succ b ih =>
    obtain ⟨t,eq⟩ := ih
    let u := 1+3*t
    let d := (3:Nat)^(b+1)
    have h : (3:Nat)^(b+3)=9*d := by
      dsimp [d]
      rw [show b+3=b+1+2 by omega,pow_add]
      ring
    change 2^period b=1+3^(b+3)*u at eq
    refine ⟨t+3*d*u^2+9*d^2*u^3,?_⟩
    rw [period_succ,mul_comm 3 (period b),pow_mul,eq,show b+1+3=b+3+1 by omega,
      pow_succ (3:Nat) (b+3),h]
    dsimp [u]
    ring

private theorem next_period {b m q : Nat} (digits : 2^m=7+3^(b+3)*q) :
    ∃ v, 2^(m+period b)=7+3^(b+3)*v ∧ v%3=(q+1)%3 := by
  obtain ⟨t,he⟩ := period_exact b
  let v := q+7*(1+3*t)+3^(b+3)*q*(1+3*t)
  refine ⟨v,?_,?_⟩
  · rw [pow_add,digits,he]
    dsimp [v]
    ring
  · have eq : v=q+1+3*(2+7*t+3^(b+2)*q*(1+3*t)) := by
      dsimp [v]
      rw [show b+3=b+2+1 by omega,pow_succ (3:Nat) (b+2)]
      ring
    omega

private theorem lift_one {b m q : Nat} (hm : m%18=16) (bound : m < period b)
    (digits : 2^m=7+3^(b+3)*q) :
    ∃ n v, n%18=16 ∧ n < period (b+1) ∧ 2^n=7+3^(b+1+3)*v := by
  obtain ⟨v1,d1,h1⟩ := next_period digits
  obtain ⟨v2,d2,h2⟩ := next_period d1
  have good : ∃ n v, n%18=16 ∧ n < 3*period b ∧ 2^n=7+3^(b+3)*v ∧ v%3=0 := by
    have div : period b=18*3^b := rfl
    by_cases zero : q%3=0
    · exact ⟨m,q,hm,by omega,digits,zero⟩
    by_cases one : v1%3=0
    · exact ⟨m+period b,v1,by omega,by omega,d1,one⟩
    exact ⟨m+period b+period b,v2,by omega,by omega,d2,by omega⟩
  obtain ⟨n,v,hn,lt,eq,dv⟩ := good
  refine ⟨n,v/3,hn,by rw [period_succ]; exact lt,?_⟩
  have split : v=3*(v/3) := by omega
  rw [eq,show b+1+3=b+3+1 by omega,pow_succ (3:Nat) (b+3),mul_assoc _ 3,←split]

theorem residue_seven (b : Nat) :
    ∃ m q, m%18=16 ∧ m < period b ∧ 2^m=7+3^(b+3)*q := by
  induction b with
  | zero => exact ⟨16,2427,by decide,by decide,by decide⟩
  | succ b ih =>
    obtain ⟨m,q,hm,lt,dg⟩ := ih
    exact lift_one hm lt dg

/-- The witness lies outside every corridor in the shared phase. -/
theorem disjoint (b : Nat) :
    ∃ m i q, m%18=16 ∧ period b ≤ m ∧ m < period (b+1) ∧
      9*i+7=2^m ∧ 2^m=7+3^(b+3)*q := by
  obtain ⟨m,q,hm,lt,dg⟩ := residue_seven b
  obtain ⟨v,hv,_⟩ := next_period dg
  have div : period b=18*3^b := rfl
  refine ⟨m+period b,3^(b+1)*v,v,by omega,by omega,by rw [period_succ]; omega,?_,hv⟩
  rw [hv,show b+3=b+1+2 by omega,pow_add]
  ring

/-- For b≥2, the exponent in this construction shares the residue 4 mod 162.
    Membership in the complement is still an explicit test. -/
theorem shared {b : Nat} (hb : 2 ≤ b) :
    ∃ i q, (4+period b)%162=4 ∧ period b ≤ 4+period b ∧ 4+period b < period (b+1) ∧
      9*i+7=2^(4+period b) ∧ 2^(4+period b)=16+3^(b+3)*q := by
  obtain ⟨t,eq⟩ := period_exact b
  have h : period b=162*3^(b-2) := by
    unfold period
    conv in (3:Nat)^b => rw [show b=b-2+2 by omega,pow_add]
    ring
  have hp := Nat.one_le_pow (b-2) 3 (by decide)
  refine ⟨1+3^(b+1)*(16*(1+3*t)),16*(1+3*t),by omega,by omega,?_,?_,?_⟩
  · rw [period_succ]
    omega
  · rw [pow_add (2:Nat) 4 (period b),eq,show b+3=b+1+2 by omega,pow_add (3:Nat) (b+1) 2]
    ring
  · rw [pow_add,eq]
    ring

end MersenneDigits
