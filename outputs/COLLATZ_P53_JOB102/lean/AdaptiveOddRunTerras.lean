import AdaptiveOddRun
import TerrasClock
namespace AdaptiveOddRun
theorem matchOrbit (a k : Nat) : orbit a k=TerrasClock.orbit a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [show k+1=1+k by omega,add,TerrasClock.orbit_add]
    change orbit (F a) k=TerrasClock.orbit (TerrasClock.shortcut a) k
    exact ih _
theorem rightTerras (h u : Nat) (hu : 0<u) (phase : 3^h*u%4=1) :
    TerrasClock.orbit (27*(2+2^h*u)-55) (h+2)=27*J h u+20 := by
  rw [←matchOrbit]
  exact right h u hu phase
theorem rightAfterEvenRunTerras (h u k q : Nat) (hu : 0<u)
    (factor : 27*(3^h*u)-1=2^k*q) (phase : q%54=13) :
    TerrasClock.orbit (27*(2+2^h*u)-55) (h+k+1)=27*(3*(q/54))+20 := by
  rw [←matchOrbit]
  exact rightAfterEvenRun h u k q hu factor phase
#print axioms rightTerras
#print axioms rightAfterEvenRunTerras
end AdaptiveOddRun
