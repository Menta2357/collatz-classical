import RedV47Cylinder
namespace RedV47
set_option maxHeartbeats 1500000
open AdaptiveOddRun
theorem evenCylinderMeet (h d k r a b e : Nat) (hb:b%2=1) :
    ∃ n s : Nat, s<2^n ∧ ∀ t : Nat,
      TerrasClock.orbit (a+2^h*b*(r+2^k*(s+2^n*t))) (h+(k+n)) =
      TerrasClock.orbit (e+3^d*(2^h*b)*(r+2^k*(s+2^n*t))) (h+(k+n)) := by
  obtain ⟨A,i,L⟩:=forcedPrefix h a b
  obtain ⟨E,j,R⟩:=forcedPrefix h e (3^d*b)
  have odd (h : Nat) : (3^h*b)%2=1 := by rw [Nat.mul_mod,RedV45.powOdd,hb]
  have C : ∀ t : Nat, orbit (a+2^h*b*t) h=A+3^i*b*t ∧
      orbit (e+3^d*(2^h*b)*t) h=E+3^(j+d)*b*t := by
    intro t
    rw [show e+3^d*(2^h*b)*t=e+2^h*(3^d*b)*t by ac_rfl,L,R,Nat.pow_add]
    exact ⟨rfl,by ac_rfl⟩
  have B : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat,
      TerrasClock.orbit (A+3^i*b*(r+2^k*(s+2^n*t))) (k+n) =
      TerrasClock.orbit (E+3^(j+d)*b*(r+2^k*(s+2^n*t))) (k+n) := by
    by_cases H:i≤j+d
    · have E1:3^(j+d)*b=3^(j+d-i)*(3^i*b) := by rw [←Nat.mul_assoc,←Nat.pow_add,show j+d-i+i=j+d by omega]
      rw [E1]
      exact cylinderMeet (j+d-i) k r A (3^i*b) E (odd i)
    · have E1:3^i*b=3^(i-(j+d))*(3^(j+d)*b) := by rw [←Nat.mul_assoc,←Nat.pow_add,show i-(j+d)+(j+d)=i by omega]
      obtain ⟨n,s,hs,J⟩:=cylinderMeet (i-(j+d)) k r E (3^(j+d)*b) A (odd _)
      refine ⟨n,s,hs,?_⟩
      intro t;rw [E1];exact (J t).symm
  obtain ⟨n,s,hs,J⟩:=B
  refine ⟨n,s,hs,?_⟩
  intro t
  rw [←matchOrbit,←matchOrbit,add (a+2^h*b*(r+2^k*(s+2^n*t))) h (k+n),add (e+3^d*(2^h*b)*(r+2^k*(s+2^n*t))) h (k+n),(C _).1,(C _).2,matchOrbit,matchOrbit]
  exact J t
#print axioms evenCylinderMeet
end RedV47
