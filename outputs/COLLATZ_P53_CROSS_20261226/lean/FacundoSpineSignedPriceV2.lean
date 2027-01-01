import ShadowBurdaDyadicSignedCycle41
namespace FacundoSpineSignedPriceV2
-- The complete ternary spine reaches the reflected label, but no
-- positive physical lift of the source within the original size can do so.
theorem boundedLift (A B d p s f : Nat)
    (BB : 0<B) (D : 0<d) (AB : 729*B≤A)
    (P : 2*p+5=A*d) (S : 2*s+1=B*(A*d))
    (F : f*p≤s) : (f*p+s)%A≠0 := by
  have Ad : A≤A*d := by
    simpa using Nat.mul_le_mul_left A (show 1≤d by omega)
  have PP : 5≤p := by omega
  have Ppos : 0<p := by omega
  have Q : 2*s+1≤3*(B*p) := by
    rw [S,←P]
    have w := Nat.mul_le_mul_left B (show 2*p+5≤3*p by omega)
    rw [Nat.mul_comm B (3*p),Nat.mul_assoc,Nat.mul_comm p B] at w
    exact w
  have V : f*p<2*B*p := by
    rw [Nat.mul_assoc]
    have H := Nat.mul_pos BB Ppos
    omega
  have FF : f<2*B := Nat.lt_of_mul_lt_mul_right V
  have Small : 5*f+1<A := by omega
  have Apos : 0<A := by omega
  intro H
  have E : 2*(f*p+s)+(5*f+1)=A*(d*(f+B)) := by
    calc
      _=f*(2*p+5)+(2*s+1) := by
        simp only [Nat.mul_add,Nat.add_mul]
        ac_rfl
      _=A*(d*(f+B)) := by
        rw [P,S]; simp only [Nat.mul_add]
        ac_rfl
  have L : (2*(f*p+s))%A=0 := by
    rw [Nat.mul_mod,H,Nat.mul_zero,Nat.zero_mod]
  have M := congrArg (fun z : Nat => z%A) E
  change (2*(f*p+s)+(5*f+1))%A=(A*(d*(f+B)))%A at M
  rw [Nat.add_mod,L,Nat.zero_add,Nat.mod_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt Small] at M
  omega

theorem signedCycle (h d p s t : Nat) (D : 0<d)
    (P : 2*p+5=3^(9+7*h)*d)
    (S : 2*s+1=3^(12+11*h)*d)
    (F : 4^t*p≤s) : (4^t*p+s)%3^(9+7*h)≠0 := by
  let B:=3^(3+4*h)
  have BB : 0<B := Nat.pow_pos (by decide)
  have A : 729*B≤3^(9+7*h) := by
    have H := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (show 6+(3+4*h)≤9+7*h by omega)
    rw [Nat.pow_add] at H
    exact H
  have S' : 2*s+1=B*(3^(9+7*h)*d) := by
    rw [S,show 12+11*h=(3+4*h)+(9+7*h) by omega,Nat.pow_add,Nat.mul_assoc]
  exact boundedLift _ B d p s (4^t) BB D A P S' F
end FacundoSpineSignedPriceV2
