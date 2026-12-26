import Nine1175Odd2Fresh
import MergeK16
import Rest28Merge

namespace Nine1175Merge
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def GuardMerge (k : Nat) : Prop := ∃ s xs,
  Nine1175Fast.q k=2*s ∧ s%2=1 ∧ MergeK16.Derives .merge xs s

theorem pay (k : Nat) (g : GuardMerge k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨s,xs,eq,odd,d⟩ := g
  have pos : 0<s := by omega
  have term := Nine1175Even.terminalEven s pos (MergeK16.sound d)
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  exact term

theorem notEven (k : Nat) (g : GuardMerge k) : ¬Nine1175Even.Guard k := by
  obtain ⟨s,xs,eq,odd,d⟩ := g
  rintro ⟨v,ls,ev,ov,dv⟩
  obtain ⟨ys,old⟩ := Rest28Merge.embedVariable dv
  have same : s=v := by omega
  subst v
  exact MergeK16.disjoint d old

theorem notOdd (k : Nat) (g : GuardMerge k) : ¬Nine1175OddAll.GuardOdd k := by
  obtain ⟨s,xs,eq,odd,d⟩ := g
  rintro ⟨v,l,h,ls,ev,ov,dv⟩
  obtain ⟨hl,ys,old⟩ := Rest28Merge.embedOdd dv
  have same : s=v := by omega
  subst v
  exact MergeK16.disjoint d old

def FreshMerge (k : Nat) : Prop := GuardMerge k ∧
  ¬Shadow1175InverseNineV2.Guard k ∧
  ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w k) ∧
  (∀ n, k≠Nine1175Odd1.k n)

end Nine1175Merge
