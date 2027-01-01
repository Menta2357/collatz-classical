import NexoJoint49c
import K2Pending112
namespace NexoCorridor50
open CollatzCharacterBridge.CoberturaInverted NexoOrigin46 NexoBase43
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1000000
def ja := (2^1102*(512*ta))/9
def jb := (2^1102*(323+512*tb)-7)/9
def J (z : Nat) := ja*v z+jb
private theorem aff (a b p q e x : Nat) (h : 9*a=e*(512*p)) (g : 9*b+7=e*(323+512*q)) :
    9*(a*x+b)+7=e*(323+512*(p*x+q)) := by
  calc
    _ = 9*a*x+(9*b+7) := by ring
    _ = _ := by rw [h,g]; ring
theorem jbook (z : Nat) : 9*J z+7=2^1102*R z :=
  aff ja jb ta tb (2^1102) (v z) (by decide +kernel) (by decide +kernel)
private theorem time (m s z : Nat) (h : 5335 ≤ m) :
    (m+s*z-5335)+5449=m+s*z+114 := by omega
theorem assemble (i z : Nat) (h : K2Origin112.Root i z)
    (p : K2Origin112.Pays112 z) (q : K2Pending112.Pays254 z)
    (pay : Transfer (J z)) : Transfer i := by
  have hr := NexoOrigin46.book z
  unfold K2Period.exp at hr
  rw [time K2Period.m0 K2Period.L z (by decide +kernel)] at hr
  have he : 2 ∣ K2Period.m0+K2Period.L*z :=
    Nat.dvd_add (by decide +kernel : 2 ∣ K2Period.m0)
      (dvd_mul_of_dvd_left (show 2 ∣ K2Period.L from ⟨3^1102,rfl⟩) z)
  exact NexoJoint49.reduce _ i (J z) (R z) h (jbook z) hr he
    (reach z (K2Pending112.rest z p q)) pay
end NexoCorridor50
