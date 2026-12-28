import RedV47AnySlope
namespace RedV47
set_option maxHeartbeats 1500000
open AdaptiveOddRun
theorem forcedPrefix (k a b : Nat) :
    ∃ A i : Nat, ∀ t : Nat, orbit (a+2^k*b*t) k=A+3^i*b*t := by
  induction k generalizing a b with
  | zero => exact ⟨a,0,fun t=>by simp [orbit]⟩
  | succ k ih =>
    let B:=RedV45.coeff a b
    have H: B=3^(a%2)*b := by
      unfold B RedV45.coeff
      by_cases P:a%2=1
      · simp [P]
      · have E:a%2=0 := by omega
        simp [E]
    obtain ⟨A,i,J⟩:=ih (F a) B
    refine ⟨A,i+a%2,?_⟩
    intro t
    have E:F (a+2^(k+1)*b*t)=F a+2^k*B*t := by
      have L:2^(k+1)*b*t=2*(b*(2^k*t)) := by rw [Nat.pow_succ];ac_rfl
      rw [L,RedV45.scaled]
      dsimp [B];congr 1;ac_rfl
    change orbit (F (a+2^(k+1)*b*t)) k=A+3^(i+a%2)*b*t
    rw [E,J,H,Nat.pow_add];ac_rfl

theorem cylinderMeet (d k r a b e : Nat) (hb:b%2=1) :
    ∃ n s : Nat, s<2^n ∧ ∀ t : Nat,
      TerrasClock.orbit (a+b*(r+2^k*(s+2^n*t))) (k+n) =
      TerrasClock.orbit (e+3^d*b*(r+2^k*(s+2^n*t))) (k+n) := by
  obtain ⟨A,i,L⟩:=forcedPrefix k (a+b*r) b
  obtain ⟨E,j,R⟩:=forcedPrefix k (e+3^d*b*r) (3^d*b)
  have odd (h : Nat) : (3^h*b)%2=1 := by rw [Nat.mul_mod,RedV45.powOdd,hb]
  have C : ∀ t : Nat, orbit (a+b*(r+2^k*t)) k=A+3^i*b*t ∧
      orbit (e+3^d*b*(r+2^k*t)) k=E+3^(j+d)*b*t := by
    intro t
    rw [show a+b*(r+2^k*t)=(a+b*r)+2^k*b*t by rw [Nat.mul_add];ac_rfl,
        show e+3^d*b*(r+2^k*t)=(e+3^d*b*r)+2^k*(3^d*b)*t by rw [Nat.mul_add];ac_rfl,
        L,R,Nat.pow_add,Nat.mul_assoc]
    exact ⟨rfl,by ac_rfl⟩
  have B : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat,
      TerrasClock.orbit (A+3^i*b*(s+2^n*t)) n =
      TerrasClock.orbit (E+3^(j+d)*b*(s+2^n*t)) n := by
    by_cases H:i≤j+d
    · have E1:3^(j+d)*b=3^(j+d-i)*(3^i*b) := by rw [←Nat.mul_assoc,←Nat.pow_add,show j+d-i+i=j+d by omega]
      exact anySlope (j+d-i) A (3^i*b) E (3^(j+d)*b) (odd i) E1
    · have E1:3^i*b=3^(i-(j+d))*(3^(j+d)*b) := by rw [←Nat.mul_assoc,←Nat.pow_add,show i-(j+d)+(j+d)=i by omega]
      obtain ⟨n,s,hs,J⟩:=anySlope (i-(j+d)) E (3^(j+d)*b) A (3^i*b) (odd _) E1
      exact ⟨n,s,hs,fun t=>(J t).symm⟩
  obtain ⟨n,s,hs,J⟩:=B
  refine ⟨n,s,hs,?_⟩
  intro t
  rw [←matchOrbit,←matchOrbit,add (a+b*(r+2^k*(s+2^n*t))) k n,
    add (e+3^d*b*(r+2^k*(s+2^n*t))) k n,(C _).1,(C _).2,matchOrbit,matchOrbit]
  exact J t
#print axioms cylinderMeet
end RedV47
