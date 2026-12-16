import P53N81Rows

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U)

set_option maxHeartbeats 3000000

/-- The four alternative cylinders and the ordinary route exhaust every t. -/
theorem transferN81 (t : Nat) (_hu : U (3098965+33554432*t))
    (ih : IH (3098965+33554432*t)) :
    Transfer (3098965+33554432*t) := by
  by_cases h1 : t%16=1
  · have eq : 3098965+33554432*t=36653397+536870912*(t/16) := by omega
    rw [eq] at ih ⊢
    exact N81A0Transfer (t/16) ih
  by_cases h10 : t%16=10
  · have eq : 3098965+33554432*t=338643285+536870912*(t/16) := by omega
    rw [eq] at ih ⊢
    exact N81A1Transfer (t/16) ih
  by_cases h8 : t%32=8
  · have eq : 3098965+33554432*t=271534421+1073741824*(t/32) := by omega
    rw [eq] at ih ⊢
    exact N81A2Transfer (t/32) ih
  by_cases h2243 : t%4096=2243
  · have eq : 3098965+33554432*t=75265689941+137438953472*(t/4096) := by omega
    rw [eq] at ih ⊢
    exact N81A3Transfer (t/4096) ih
  · exact N81BTransfer t ih (n81FlexL t h1 h8 h10 h2243)

end P53Flex
