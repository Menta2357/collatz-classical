import CollatzResidualBase0Rank0A1119171387

namespace A797Prelude

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside Hit)
open A11OrderedRestoration (Rows Row1917 Row1387 JointHit)

def Phase797 (i : Nat) : Prop := i%2048=797
def Rows797 (i : Nat) : Prop := Rows i ∨ Phase797 i
def Later797 (i : Nat) : Prop := Row1387 i ∨ Phase797 i
def Exterior797 : Prop := Outside (fun i => JointHit i ∨ Phase797 i)

theorem safe_disjoint (i : Nat) (si : A1563Bridge.Safe i) :
    ¬(JointHit i ∨ Phase797 i) := by
  intro h
  rcases h with h | h
  · exact A11OrderedRestoration.safe_disjoint_joint i si h
  · unfold A1563Bridge.Safe at si
    unfold Phase797 at h
    omega

theorem restore1431 (rem : Exterior797) : Outside Rows797 := by
  have src := CollatzResidualBase0Rank0A111431.sourcesFor rem safe_disjoint
  intro i ha hf n443 n205 n343 n38 notRows
  by_cases hh : Hit i
  · exact CollatzResidualBase0Rank0A111431.paid src i hh
  · apply rem i ha hf n443 n205 n343 n38
    intro h
    rcases h with h | h
    · rcases h with h | h
      · exact hh h
      · exact notRows (Or.inl h)
    · exact notRows (Or.inr h)

end A797Prelude
