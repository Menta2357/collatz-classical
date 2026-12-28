import RedV47EvenCylinder
namespace RedV47
set_option maxHeartbeats 1500000
def sync (a b e f w : Nat) : Prop :=
  ∃ n : Nat, TerrasClock.orbit (a+b*w) n=TerrasClock.orbit (e+f*w) n
theorem doubleCylinderMeet (h d a b e H D A B E k r : Nat)
    (hb:b%2=1) (hB:B%2=1) :
    ∃ n s : Nat, s<2^n ∧ ∀ t : Nat,
      let w:=r+2^k*(s+2^n*t)
      sync a (2^h*b) e (3^d*(2^h*b)) w ∧
      sync A (2^H*B) E (3^D*(2^H*B)) w := by
  obtain ⟨n,s,hs,J⟩:=evenCylinderMeet h d k r a b e hb
  obtain ⟨m,q,hq,K⟩:=evenCylinderMeet H D (k+n) (r+2^k*s) A B E hB
  refine ⟨n+m,s+2^n*q,?_,?_⟩
  · rw [Nat.pow_add]
    have X : 2^n*(q+1)≤2^n*2^m := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,Nat.mul_one] at X
    omega
  · intro t
    let w:=r+2^k*(s+2^n*q+2^(n+m)*t)
    change sync a (2^h*b) e (3^d*(2^h*b)) w ∧ sync A (2^H*B) E (3^D*(2^H*B)) w
    have X:w=r+2^k*(s+2^n*(q+2^m*t)) := by
      dsimp [w];simp only [Nat.pow_add,Nat.mul_add];ac_rfl
    have Y:w=r+2^k*s+2^(k+n)*(q+2^m*t) := by
      rw [X,Nat.pow_add,Nat.mul_add];ac_rfl
    constructor
    · refine ⟨h+(k+n),?_⟩
      rw [X];exact J (q+2^m*t)
    · refine ⟨H+(k+n+m),?_⟩
      rw [Y];exact K t
#print axioms doubleCylinderMeet
end RedV47
