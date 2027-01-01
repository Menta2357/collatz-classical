import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MersenneValleyLift
set_option maxHeartbeats 1500000

/-- Adding this increment leaves all ternary guards modulo 1458 untouched. -/
theorem stride (h : Nat) :
    ∃ u : Nat, u%2=1 ∧ 3^(1458*2^h)=1+2^(h+3)*u := by
  induction h with
  | zero => exact ⟨(3^1458-1)/8,by decide +kernel,by decide +kernel⟩
  | succ h ih =>
    obtain ⟨u,odd,eq⟩ := ih
    refine ⟨u+2^(h+2)*u^2,?_,?_⟩
    · rw [show (2:Nat)^(h+2)*u^2=2*(2^(h+1)*u^2) by rw [pow_succ (2:Nat) (h+1)]; ring]
      omega
    · rw [pow_succ (2:Nat) h,←mul_assoc,pow_mul,eq,show h+1+3=h+2+2 by omega,
        show h+3=h+2+1 by omega,pow_succ (2:Nat) (h+2),pow_add (2:Nat) (h+2) 2]
      ring

private theorem next_digit {h m t : Nat}
    (eq : 3^(m+2)+39=2^(h+3)*t) :
    ∃ n v, n%1458=m%1458 ∧ m ≤ n ∧ 3^(n+2)+39=2^(h+1+3)*v := by
  obtain ⟨u,odd,incr⟩ := stride h
  have shift : (2:Nat)^(h+1+3)=2^(h+3)*2 := by rw [show h+1+3=h+3+1 by omega,pow_succ]
  by_cases even : t%2=0
  · exact ⟨m,t/2,rfl,Nat.le_refl _,by rw [eq,shift,mul_assoc,show 2*(t/2)=t by omega]⟩
  let v := t+3^(m+2)*u
  have prod : (3^(m+2)*u)%2=1 := by
    rw [Nat.mul_mod,odd,Nat.pow_mod,show (3:Nat)%2=1 by decide,one_pow]
    decide
  have ve : 2*(v/2)=v := by dsimp [v]; omega
  refine ⟨m+1458*2^h,v/2,by omega,by omega,?_⟩
  rw [show m+1458*2^h+2=m+2+1458*2^h by omega,pow_add (3:Nat) (m+2),incr,
    shift,mul_assoc (2^(h+3)) 2,ve]
  dsimp [v]
  nlinarith only [eq]

theorem lift_digits (a cut h : Nat) (phase : a=4 ∨ a=16) :
    ∃ m t, m%1458=a ∧ cut ≤ m ∧ 3^(m+2)+39=2^(h+3)*t := by
  induction h with
  | zero =>
    let m := a+1458*cut
    have hm : m%2=0 := by dsimp [m]; omega
    have mod8 : 3^(m+2)%8=1 := by
      conv in (3:Nat)^(m+2) => rw [show m+2=2*(m/2+1) by omega,pow_mul]
      rw [Nat.pow_mod,show (3:Nat)^2%8=1 by decide,one_pow]
      decide
    refine ⟨m,(3^(m+2)+39)/8,by dsimp [m]; omega,by dsimp [m]; omega,?_⟩
    change 3^(m+2)+39=8*((3^(m+2)+39)/8)
    omega
  | succ h ih =>
    obtain ⟨m,t,r,lb,eq⟩ := ih
    obtain ⟨n,v,r',lb',e⟩ := next_digit eq
    exact ⟨n,v,r'.trans r,lb.trans lb',e⟩

theorem origin {m : Nat} (phase : m%6=4) : ∃ i : Nat, 9*i+7=2^m := by
  have mod9 : (2:Nat)^m%9=7 := by
    conv in (2:Nat)^m => rw [show m=4+6*(m/6) by omega,pow_add,pow_mul]
    have rest : ((2:Nat)^6)^(m/6)%9=1 := by
      rw [Nat.pow_mod,show (2:Nat)^6%9=1 by decide,one_pow]
      decide
    rw [Nat.mul_mod,rest]
    decide
  exact ⟨2^m/9,by omega⟩

theorem valley (a cut N : Nat) (phase : a=4 ∨ a=16) (positive : 0<N) :
    ∃ m i V u, m%1458=a ∧ cut ≤ m ∧ 9*i+7=2^m ∧
      8*V+1=3^(m+2) ∧ V%2=1 ∧ V+5=8^N*u := by
  obtain ⟨m,u,r,lb,eq⟩ := lift_digits a cut (3*N) phase
  obtain ⟨i,entry⟩ := origin (show m%6=4 by omega)
  have scale : 2^(3*N+3)*u=8*(8^N*u) := by
    rw [pow_add,pow_mul,show (2:Nat)^3=8 by decide]
    ring
  have up : 0<u := by
    by_contra no
    rw [show u=0 by omega,mul_zero] at eq
    exact Nat.succ_ne_zero _ eq
  obtain ⟨j,hj⟩ : ∃ j, N=j+1 := ⟨N-1,by omega⟩
  have factor : 8^N*u=8*(8^j*u) := by rw [hj,pow_succ]; ring
  have high : 0<8^j*u := by positivity
  exact ⟨m,i,8^N*u-5,u,r,lb,entry,by omega,by omega,by omega⟩

end MersenneValleyLift
