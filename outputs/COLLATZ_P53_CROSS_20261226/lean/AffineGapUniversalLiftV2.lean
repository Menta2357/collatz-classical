import SignedRationalUniversalDirectFamilies
namespace AffineGapUniversalLiftV2
open TerrasClock SignedRationalShadowGeneralV2
set_option maxHeartbeats 600000
def X (p a t : Nat) := p+3^a*t
private theorem pow3odd (j : Nat) : 3^j%2=1 := by
  induction j with
  | zero=>decide
  | succ j ih=>rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem affineBook (p q a b j t : Nat) (E : b=a+j) :
    P j*(X p a t:Int)=(X q b t:Int)+(P j*(p:Int)-(q:Int)) := by
  unfold X P
  rw [E,Nat.pow_add,Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_add]
  have F : ((3^j:Nat):Int)*((3^a:Nat):Int)*(t:Int)=((3^a:Nat):Int)*((3^j:Nat):Int)*(t:Int) := by ac_rfl
  rw [←Int.mul_assoc,F]
  omega
theorem good (p q a b : Nat) (AB : a≤b) (Q : a=b ∨ q%3≠0) :
    ∃ k l t0 : Nat, t0<2^l ∧ ∀ t,
      orbit (X p a (t0+2^l*t)) k=orbit (X q b (t0+2^l*t)) k := by
  let j:=b-a
  let A:=P j*(p:Int)-(q:Int)
  have J : b=a+j := by unfold j; omega
  have C : j=0 ∨ A%3≠0 := by
    by_cases JJ : j=0
    · exact Or.inl JJ
    · right
      have Q' : q%3≠0 := by rcases Q with L|L <;> omega
      have P3 := divP j (by omega)
      have M : (P j*(p:Int))%3=0 := by rw [Int.mul_emod,P3]; simp
      have Q3 : (q:Int)%3≠0 := by exact_mod_cast Q'
      unfold A
      omega
  obtain ⟨k,g,K,F⟩ := physical j A C
  obtain ⟨l,z,Z,S⟩ := DyadicUniversalSignedGap.universal g
  obtain ⟨t0,lt,T⟩ := ShadowBurdaDyadicAffineLift.lift q (3^b) k l z (pow3odd b) Z
  refine ⟨k+l,k+l,t0,lt,?_⟩
  intro t
  obtain ⟨w,W⟩ := T t
  let H:=z+2^l*w
  let u:=t0+2^(k+l)*t
  have R : X q b u=2^k*H := W
  have M : P j*(X p a u:Int)=D k*(H:Int)+A := by
    rw [affineBook p q a b j u J,R]
    unfold D A
    rw [Int.natCast_mul]
  have E := F (X p a u) H M
  have U : orbit (X q b u) k=H := by rw [R,SignedRationalShadowCycle41V2.evens]
  have Hz : H%2^l=z := by unfold H; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt Z]
  change orbit (X p a u) (k+l)=orbit (X q b u) (k+l)
  calc
    _=orbit (orbit (X p a u) k) l := orbit_add ..
    _=orbit H l := (S H _ Hz E).symm
    _=orbit (orbit (X q b u) k) l := by rw [U]
    _=_ := (orbit_add ..).symm
end AffineGapUniversalLiftV2
