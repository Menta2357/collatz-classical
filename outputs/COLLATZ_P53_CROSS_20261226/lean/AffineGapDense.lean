import AffineGapUniversalV2
namespace AffineGapDense
open TerrasClock AffineGapUniversalLiftV2 AffineGapUniversalV2
set_option maxHeartbeats 600000
theorem book (N p a r : Nat) :
    ∃ P A, ∀ t, orbit (X p a (r+2^N*t)) N=X P A t := by
  induction N generalizing p a r with
  | zero =>
    exact ⟨X p a r,a,fun t=>by simp [X,orbit,Nat.mul_add,Nat.add_assoc]⟩
  | succ N ih =>
    let s:=r%2
    let j:=r/2
    obtain ⟨P,A,F⟩ := ih (shortcut (X p a s)) (a+delta (X p a s)) j
    refine ⟨P,A,?_⟩
    intro t
    have B : r+2^(N+1)*t=s+2*(j+2^N*t) := by
      have R := Nat.mod_add_div r 2
      unfold s j
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add]
      omega
    rw [B,show N+1=1+N by omega,orbit_add]
    change orbit (shortcut (X p a (s+2*(j+2^N*t)))) N=X P A t
    rw [stepPrefix,F]
-- Topological density in the dyadic parameter: every prefix has a refining
-- infinite class. Does not assert any lower bound for its relative measure.
theorem dense (p q a b N r : Nat) (R : r<2^N) :
    ∃ l v k : Nat, v<2^(N+l) ∧ v%2^N=r ∧ ∀ t,
      orbit (X p a (v+2^(N+l)*t)) k=orbit (X q b (v+2^(N+l)*t)) k := by
  obtain ⟨P,A,F⟩ := book N p a r
  obtain ⟨Q,B,G⟩ := book N q b r
  obtain ⟨k,l,s,S,H⟩ := AffineGapUniversalV2.universal P Q A B
  let v:=r+2^N*s
  refine ⟨l,v,N+k,?_,?_,?_⟩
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
    rw [V,orbit_add,orbit_add,F,G,H]
theorem denseTransfer (N r : Nat) (R : r<2^N) :
    ∃ l v k : Nat, v<2^(N+l) ∧ v%2^N=r ∧ ∀ t,
      orbit (3*(v+2^(N+l)*t)+2) k=orbit (27*(v+2^(N+l)*t)+20) k := by
  obtain ⟨l,v,k,V,E,F⟩ := dense 2 20 1 3 N r R
  refine ⟨l,v,k,V,E,?_⟩
  intro t
  have H := F t
  unfold X at H
  rw [show (3:Nat)^1=3 by decide,show (3:Nat)^3=27 by decide,Nat.add_comm 2,Nat.add_comm 20] at H
  exact H
end AffineGapDense
