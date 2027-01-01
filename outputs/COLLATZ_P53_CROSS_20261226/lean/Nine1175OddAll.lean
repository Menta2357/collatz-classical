import Nine1175Odd1Fresh

namespace Nine1175OddAll
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def GuardOdd (k : Nat) : Prop := ∃ s l h ls,
  Nine1175Fast.q k=2*s ∧ s%2=1 ∧ OddK16.Derives l h ls s

theorem pay (k : Nat) (g : GuardOdd k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨s,l,h,ls,eq,odd,derives⟩ := g
  have pos : 0<s := by omega
  have term := Nine1175Even.terminalEven s pos (OddK16.sound derives)
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  exact term

theorem notEven (k : Nat) (g : GuardOdd k) : ¬Nine1175Even.Guard k := by
  obtain ⟨s,l,h,ls,eq,odd,derives⟩ := g
  rintro ⟨v,js,ev,ov,dv⟩
  exact OddK16.separateWords derives dv (by rw [eq] at ev; omega)

def FreshOdd (k : Nat) : Prop := GuardOdd k ∧
  ¬Shadow1175InverseNineV2.Guard k ∧
  ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w k) ∧
  (∀ n, k≠Nine1175Odd1.k n)

theorem payFresh (k : Nat) (g : FreshOdd k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) :=
  pay k g.1

end Nine1175OddAll
