import P53FlexAdmission

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U Down rank D)

/-- Rebase every U-dependency under a nonincreasing original rank.
    No Down(a,b) premise is introduced. -/
theorem rebaseIH {a b : Nat} (ih : IH a) (hle : rank b≤rank a) : IH b := by
  intro j uj dbj
  apply ih j uj
  unfold Down at *
  omega

theorem payD {a b : Nat} (ih : IH a) (hd : D b)
    (hle : rank b≤rank a) : Transfer b := by
  obtain ⟨t,eq⟩ := (P53Three.D_iff b).mp hd
  subst b
  exact P53Three.transferD t (rebaseIH ih hle)

end P53Flex
