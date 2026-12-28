import AffineCommonCoreDense
namespace AffineCommonCoreAsync
open TerrasClock AffineGapUniversalLiftV2
set_option maxHeartbeats 600000
theorem fiber (p q a b h j c : Nat) (odd : c%2=1) :
    ∃ k l s : Nat, s<2^l ∧ ∀ t,
      orbit (X p a (2^h*c*(s+2^l*t))) (h+k) =
      orbit (X q b (2^j*c*(s+2^l*t))) (j+k) := by
  obtain ⟨P,A,F⟩ := AffineGapDense.book h p a 0
  obtain ⟨Q,B,G⟩ := AffineGapDense.book j q b 0
  obtain ⟨k,l,v,V,H⟩ := AffineGapUniversalV2.universal P Q A B
  obtain ⟨s,S,J⟩ := ShadowBurdaDyadicAffineLift.lift 0 c 0 l v odd V
  simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul] at S J
  refine ⟨k,l,s,S,?_⟩
  intro t
  obtain ⟨z,Z⟩ := J t
  have E (m : Nat) : 2^m*c*(s+2^l*t)=0+2^m*(v+2^l*z) := by
    rw [Nat.zero_add,Nat.mul_assoc,Z]
  rw [E h,E j,orbit_add,orbit_add,F,G,H]
theorem dense (p q a b h j c N r : Nat) (odd : c%2=1) (R : r<2^N) :
    ∃ k l s : Nat, s<2^(N+l) ∧ s%2^N=r ∧ ∀ t,
      orbit (X p a (2^h*c*(s+2^(N+l)*t))) (h+N+k) =
      orbit (X q b (2^j*c*(s+2^(N+l)*t))) (j+N+k) := by
  let P:=X p a (2^h*c*r)
  let Q:=X q b (2^j*c*r)
  obtain ⟨k,l,s,S,F⟩ := fiber P Q a b (h+N) (j+N) c odd
  let v:=r+2^N*s
  refine ⟨k,l,v,?_,?_,?_⟩
  · have V := Nat.mul_le_mul_left (2^N) (show s+1≤2^l by omega)
    rw [Nat.mul_add,Nat.mul_one] at V
    unfold v
    rw [Nat.pow_add]
    omega
  · unfold v
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt R]
  · intro t
    have V : v+2^(N+l)*t=r+2^N*(s+2^l*t) := by
      unfold v
      rw [Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    have L (p a h : Nat) : X p a (2^h*c*(r+2^N*(s+2^l*t))) =
        X (X p a (2^h*c*r)) a (2^(h+N)*c*(s+2^l*t)) := by
      unfold X
      simp only [Nat.pow_add,Nat.mul_add,Nat.mul_assoc]
      ac_rfl
    rw [V,L,L]
    exact F t
end AffineCommonCoreAsync
