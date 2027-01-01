import MER262Books
namespace MER262
set_option exponentiation.threshold 8192
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
def N : Nat := 4398741623968362810202059907227882362242194706619547
def n (r : Nat) := N + 81*2^169*r
def w (r : Nat) := 328096648061330156348524522198646923388443093039523971 + 9*2^175*n r
def i (r : Nat) := (3^287*w r-1-20*2^164)/(27*2^164)
def j (r : Nat) := (2^286*w r-7)/9



theorem scale (a b d N r W D : Nat) (u : a+b*N=W) (v : b*d=D) :
    a+b*(N+d*r)=W+D*r := by
  rw [Nat.mul_add,←Nat.add_assoc,u,←Nat.mul_assoc,v]

theorem wBook (r : Nat) : w r=w 0+3^6*2^344*r :=
  scale 328096648061330156348524522198646923388443093039523971 (9*2^175) (81*2^169)
    N r (w 0) (3^6*2^344) (by decide +kernel) (by decide +kernel)

theorem affine (A a b c D x d u v r : Nat) (P : 0<D)
    (base : A*u=D*x+c+b) (step : A*v=D*d) (line : a=u+v*r) :
    (A*a-b-c)/D=x+d*r := by
  apply Nat.div_eq_of_eq_mul_right P
  rw [line,Nat.mul_add,base,←Nat.mul_assoc A v,step,Nat.mul_add D,←Nat.mul_assoc D d]
  omega

theorem iBook (r : Nat) : i r=i 0+2^180*3^290*r :=
  affine (3^287) (w r) 1 (20*2^164) (27*2^164) (i 0) (2^180*3^290) (w 0)
    (3^6*2^344) r (by decide +kernel) (by decide +kernel) (by decide +kernel) (wBook r)

theorem jBook (r : Nat) : j r=j 0+81*2^630*r :=
  affine (2^286) (w r) 7 0 9 (j 0) (81*2^630) (w 0) (3^6*2^344) r
    (by decide) (by decide +kernel) (by decide +kernel) (wBook r)

theorem extend (a d r c : Nat) (big : 2^580≤a) (dy : 2^180 ∣ 9*a+7) (tr : a%81=c)
    (div : 2^180 ∣ d) (tri : d%81=0) :
    2^580≤a+d*r ∧ 2^180 ∣ 9*(a+d*r)+7 ∧ (a+d*r)%81=c := by
  refine ⟨big.trans (Nat.le_add_right _ _),?_,?_⟩
  · rw [Nat.mul_add,Nat.add_right_comm]
    obtain ⟨k,hk⟩ := dy
    obtain ⟨l,hl⟩ := div
    refine ⟨k+9*l*r,?_⟩
    rw [hk,hl]
    ring
  · rw [Nat.add_mod,tr,Nat.mul_mod,tri,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,←tr,Nat.mod_mod]

theorem iFacts (r : Nat) : 2^580≤i r ∧ 2^180 ∣ 9*i r+7 ∧ i r%81=15 := by
  rw [iBook]
  exact extend (i 0) (2^180*3^290) r 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem jFacts (r : Nat) : 2^580≤j r ∧ 2^180 ∣ 9*j r+7 ∧ j r%81=42 := by
  rw [jBook]
  exact extend (j 0) (81*2^630) r 42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
end MER262

