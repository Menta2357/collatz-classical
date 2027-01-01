import SignedRationalShadowGeneralV2
namespace SignedRationalShadowCycle41V2
open TerrasClock SignedRationalShadowGeneralV2
open ShadowBurdaDyadicSignedOddRunUniformV2
set_option maxHeartbeats 600000
def e (h : Nat) := 1+4*h
def m (h : Nat) := 12+11*h
def r (h : Nat) := 11+7*h
def a (h : Nat) : Int := (1-41*P (e h))/2
theorem addPow (u v : Nat) : P (u+v)=P u*P v := by
  simp [P,Nat.pow_add,Int.natCast_mul]
theorem aEq (h : Nat) : 2*a h=1-41*P (e h) := by
  unfold a
  have E := oddP (e h)
  omega
theorem unit (h : Nat) : a h%3≠0 := by
  have F := aEq h
  have M := divP (e h) (by unfold e; omega)
  omega
theorem evens (k x : Nat) : orbit (2^k*x) k=x := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add]
    rw [show (2:Nat)^(1+k)*x=2*(2^k*x) by rw [Nat.pow_add]; simp [Nat.mul_assoc]]
    change orbit (shortcut (2*(2^k*x))) k=x
    have H : shortcut (2*(2^k*x))=2^k*x := by unfold shortcut; rw [if_neg (by omega)]; omega
    rw [H,ih]
theorem normal (h n d H k : Nat) (N : n=4 ∨ n=5) (d0 : 0<d)
    (E : 3^(m h)*d=1+2^(k+1)*H) :
    orbit (c (m h) d) (m h+1+k)=H ∧
    P (e h)*(orbit (x n (m h) d) (m h+1):Int)=D k*(H:Int)+a h := by
  obtain ⟨L,R⟩ := ShadowBurdaDyadicSignedCycle41.cut n h d N d0
  change orbit (c (m h) d) (m h)+1=3^(m h)*d at L
  change orbit (x n (m h) d) (m h)+41=3^(r h)*d at R
  rw [E,Nat.pow_succ',Nat.mul_assoc] at L
  have Q : orbit (c (m h) d) (m h)=2*(2^k*H) := by omega
  have F : shortcut (2*(2^k*H))=2^k*H := by unfold shortcut; rw [if_neg (by omega)]; omega
  have O : 3^(m h)*d%2=1 := by rw [E,Nat.pow_succ',Nat.mul_assoc]; omega
  have A : 3^r h%2=1 := by have J:=oddP (r h); unfold P at J; exact_mod_cast J
  have B : 3^m h%2=1 := by have J:=oddP (m h); unfold P at J; exact_mod_cast J
  have dOdd : d%2=1 := by rw [Nat.mul_mod,B,Nat.one_mul,Nat.mod_mod] at O; exact O
  have W : (3^(r h)*d)%2=1 := by rw [Nat.mul_mod,A,dOdd]
  have R0 : (orbit (x n (m h) d) (m h))%2=0 := by omega
  have R1 : 2*orbit (x n (m h) d) (m h+1)+41=3^(r h)*d := by
    rw [orbit_add]
    change 2*shortcut (orbit (x n (m h) d) (m h))+41=3^(r h)*d
    unfold shortcut
    rw [if_neg (by omega)]
    omega
  refine ⟨?_,?_⟩
  · rw [orbit_add,orbit_add,Q]
    change orbit (shortcut (2*(2^k*H))) k=H
    rw [F,evens]
  · have R2 : 2*(orbit (x n (m h) d) (m h+1):Int)+41=P (r h)*(d:Int) := by
      unfold P; exact_mod_cast R1
    have E2 : P (m h)*(d:Int)=1+2*(D k*(H:Int)) := by
      have X : 3^(m h)*d=1+2*(2^k*H) := by rw [E,Nat.pow_succ',Nat.mul_assoc]
      unfold P D; exact_mod_cast X
    have G : m h=e h+r h := by unfold m e r; omega
    have J : P (m h)=P (e h)*P (r h) := by rw [G,addPow]
    have F := congrArg (fun z : Int => P (e h)*z) R2
    change P (e h)*(2*(orbit (x n (m h) d) (m h+1):Int)+41)=P (e h)*(P (r h)*(d:Int)) at F
    rw [Int.mul_add,←Int.mul_assoc (P (e h)) (P (r h)) (d:Int),←J,E2,←Int.mul_assoc (P (e h)) 2 _,Int.mul_comm (P (e h)) 2,Int.mul_assoc,Int.mul_comm (P (e h)) 41] at F
    have Aa := aEq h
    omega
theorem uniform (h : Nat) :
    ∃ k : Nat, ∃ b : Int, e h≤k ∧ ∀ n d H : Nat, (n=4 ∨ n=5) → 0<d →
    3^(m h)*d=1+2^(k+1)*H →
    orbit (c (m h) d) (m h+1+k)=H ∧
      (orbit (x n (m h) d) (m h+1+k):Int)=(H:Int)+b := by
  obtain ⟨k,b,K,F⟩ := physical (e h) (a h) (Or.inr (unit h))
  refine ⟨k,b,K,?_⟩
  intro n d H N D E
  obtain ⟨L,R⟩ := normal h n d H k N D E
  exact ⟨L,by rw [orbit_add]; exact F _ _ R⟩
end SignedRationalShadowCycle41V2
