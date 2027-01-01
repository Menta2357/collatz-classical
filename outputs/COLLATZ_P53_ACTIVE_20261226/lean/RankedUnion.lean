import CollatzResidualBase0Rank0P53Blind2
import MultiBlind2
import PortV7TerminalWideUnion

namespace RankedUnion
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)

-- A rule may use smaller indices even inside the same collection of rules.
def Lower (base : Nat → Prop) (i : Nat) : Prop :=
  ∀ j, LiveNow j → ¬ base j → NewDown i j → Transfer j

def Solves (base domain : Nat → Prop) : Prop :=
  ∀ i, domain i → LiveNow i → ¬ base i → Lower base i → Transfer i

theorem union {base : Nat → Prop} {α : Type} (part : α → Nat → Prop)
    (all : ∀ a, Solves base (part a)) :
    Solves base (fun i => ∃ a, part a i) := by
  rintro i ⟨a,h⟩
  exact all a i h

theorem cut {base domain : Nat → Prop} (localRule : Solves base domain) :
    Rest base ↔ Rest (fun i => base i ∨ domain i) := by
  constructor
  · intro h i hi hn
    exact h i hi (fun b => hn (.inl b))
  intro ext
  have pay : ∀ r : Nat, ∀ i, newRank i = r → LiveNow i → ¬ base i → Transfer i := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih i eq hi out
    by_cases h : domain i
    · apply localRule i h hi out
      intro j hj keep down
      have lt : newRank j < r := by
        unfold NewDown at down
        omega
      exact ih (newRank j) lt j rfl hj keep
    · exact ext i hi (fun c => c.elim out h)
  exact fun i hi out => pay (newRank i) i rfl hi out

theorem complete {base domain : Nat → Prop} (localRule : Solves base domain)
    (covers : ∀ i, LiveNow i → ¬ base i → domain i) : Rest base := by
  apply (cut localRule).mpr
  intro i hi hn
  exact (hn (.inr (covers i hi (fun h => hn (.inl h))))).elim

-- In a hypothetical failure every family with a local proof excludes
-- the least-rank failing index, including when domains overlap.
theorem obstruction (base : Nat → Prop) (bad : ¬Rest base) :
    ∃ i, LiveNow i ∧ ¬base i ∧ ¬Transfer i ∧ Lower base i ∧
      ∀ domain, Solves base domain → ¬domain i := by
  classical
  apply Classical.byContradiction
  intro absent
  apply bad
  apply complete (base:=base) (domain:=fun _ => True) _ (by intros; trivial)
  intro i _ hi out lower
  apply Classical.byContradiction
  intro fails
  exact absent ⟨i,hi,out,fails,lower,fun d h m => fails (h i m hi out lower)⟩

#print axioms cut
#print axioms obstruction
end RankedUnion
