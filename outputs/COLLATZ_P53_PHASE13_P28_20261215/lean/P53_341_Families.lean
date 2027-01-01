import P53N81All
import P53N209Rows

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U)

/-- The original index throughout both physical routes. -/
def a (n : Nat) : Nat := 444757+32768*n

theorem phase341 (n : Nat) : (a n)%2048=341 := by
  unfold a
  omega

theorem n81 (t : Nat)
    (hu : U (a (81+1024*t))) (ih : IH (a (81+1024*t))) :
    Transfer (a (81+1024*t)) := by
  have eq : a (81+1024*t)=3098965+33554432*t := by unfold a; omega
  rw [eq] at hu ih ⊢
  exact transferN81 t hu ih

theorem n209 (t : Nat)
    (hu : U (a (209+1024*t))) (ih : IH (a (209+1024*t))) :
    Transfer (a (209+1024*t)) := by
  have eq : a (209+1024*t)=7293269+33554432*t := by unfold a; omega
  rw [eq] at hu ih ⊢
  exact transferN209 t hu ih

end P53Flex
