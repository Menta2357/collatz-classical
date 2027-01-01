import A7971387

namespace A797Order

open CollatzResidualBase0Rank0A111431 (Outside)
open A11OrderedRestoration (Row1917 Row1387 Rows)

theorem restore1917 (rem : A797Prelude.Exterior797) :
    Outside A797Prelude.Later797 := by
  have early := A797Prelude.restore1431 rem
  intro i ha hf n443 n205 n343 n38 notLater
  by_cases h1917 : Row1917 i
  · exact A7971917.pays1917 early i
      ⟨ha,hf,n443,n205,n343,n38⟩ h1917
  · apply early i ha hf n443 n205 n343 n38
    intro h
    rcases h with h | h
    · rcases h with h | h
      · exact h1917 h
      · exact notLater (Or.inl h)
    · exact notLater (Or.inr h)

theorem restore1387 (rem : A797Prelude.Exterior797) :
    Outside A797Prelude.Phase797 := by
  have middle := restore1917 rem
  intro i ha hf n443 n205 n343 n38 not797
  by_cases h1387 : Row1387 i
  · exact A7971387.pay1387 middle i
      ⟨ha,hf,n443,n205,n343,n38⟩ h1387
  · apply middle i ha hf n443 n205 n343 n38
    intro h
    rcases h with h | h
    · exact h1387 h
    · exact not797 h

end A797Order
