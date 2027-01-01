import NexoOrigin133
import NexoFoldBridge131
namespace NexoGuard134
open NexoOrigin133 NexoFoldBridge131 CentralBridge CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
def Guard (i : Nat) := ∃ z m a n : Nat, 9*i+7=2^5335*u z ∧ 9*i+7=2^m*a ∧ 0<a ∧ Fold (3^m*a) n
private theorem align (v q r d : Nat) (h : 3^1101*r+d=2^5449*v) (e : q=2^5335*v) :
    3^1102*(3*r)+9*d=9*(2^114*q) := by
  have E : 3^1102=3*3^1101 := by decide +kernel
  have rhs : 2^114*q=3^1101*r+d := by rw [e,←Nat.mul_assoc,←Nat.pow_add,h]
  have scale (a b c : Nat) : 3*a*(3*b)+9*c=9*(a*b+c) := by ring
  rw [rhs,E]
  exact scale _ _ _
private theorem finish (i j r k : Nat) (h : Converges r) (ax : orbit (X j) 1102=r)
    (right : orbit (Y j) (1216+k)=orbit (Y i) k) (p : Transfer j) : Converges (Y i) := by
  have x := (converges_shift (X j) 1102).mp (ax.symm ▸ h)
  have out := (converges_shift (Y j) (1216+k)).mpr (p x)
  rw [right] at out
  exact (converges_shift _ _).mp out
theorem pay (i : Nat) (g : Guard i)
    (cone : NexoStrictCone.Cone P53Balance.newRank LiveNow K17FirstTwo.Candidate Transfer i) : Transfer i := by
  obtain ⟨z,m,a,n,e,f,p,fold⟩ := g
  have right := NexoFoldBridge131.core m i (NexoOrigin133.J z) (R z) PrincipalJKL.D 1102 114 a n f (jbook z)
    (align (u z) (2^m*a) (R z) PrincipalJKL.D (NexoOrigin133.book z) (f.symm.trans e)) (by decide +kernel) p fold
  intro hx
  have h := NexoOrigin133.reach z (NexoChain132.chain i z e cone ((NexoOrigin133.anchor i z e).mp hx))
  exact finish i (NexoOrigin133.J z) (R z) (m+n) h (NexoJ47.left _ _ (jbook z)) right (payJ i z e cone)
end NexoGuard134
