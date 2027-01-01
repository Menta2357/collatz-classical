import RedV47DoubleCylinder
namespace RedV48
set_option maxHeartbeats 1500000
structure AffPair where
  h : Nat
  d : Nat
  a : Nat
  b : Nat
  e : Nat
  odd : b%2=1

def meet (p : AffPair) (w : Nat) : Prop :=
  RedV47.sync p.a (2^p.h*p.b) p.e (3^p.d*(2^p.h*p.b)) w
def AllMeet (ps : List AffPair) (w : Nat) : Prop :=
  ∀ p : AffPair, p∈ps → meet p w
theorem network (ps : List AffPair) :
    ∀ k r : Nat, ∃ n s : Nat, s<2^n ∧ ∀ t : Nat,
      AllMeet ps (r+2^k*(s+2^n*t)) := by
  induction ps with
  | nil =>
    intro k r
    exact ⟨0,0,by decide,fun t p mem=>by simp at mem⟩
  | cons p ps ih =>
    intro k r
    obtain ⟨n,s,hs,J⟩:=RedV47.evenCylinderMeet p.h p.d k r p.a p.b p.e p.odd
    obtain ⟨m,q,hq,K⟩:=ih (k+n) (r+2^k*s)
    refine ⟨n+m,s+2^n*q,?_,?_⟩
    · rw [Nat.pow_add]
      have X:2^n*(q+1)≤2^n*2^m := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add,Nat.mul_one] at X
      omega
    · intro t u mem
      let w:=r+2^k*(s+2^n*q+2^(n+m)*t)
      change meet u w
      have X:w=r+2^k*(s+2^n*(q+2^m*t)) := by dsimp [w];simp only [Nat.pow_add,Nat.mul_add];ac_rfl
      have Y:w=r+2^k*s+2^(k+n)*(q+2^m*t) := by rw [X,Nat.pow_add,Nat.mul_add];ac_rfl
      rcases List.mem_cons.mp mem with H|H
      · subst u
        rw [X]
        exact ⟨p.h+(k+n),J (q+2^m*t)⟩
      · rw [Y]
        exact K t u H
#print axioms network
end RedV48
