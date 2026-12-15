import P53Phase341Selector

namespace P53Pair

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

def Inside (i : Nat) : Prop := i%2048=341 ∨ i%2048=1075

instance (i : Nat) : Decidable (Inside i) := by
  unfold Inside
  infer_instance

/-- Fixed once for both sectors and every intermediate source. -/
def rank (i : Nat) : Nat := (if Inside i then 4096 else 1)*(2*i+1)
def Down (i j : Nat) : Prop := 4096*rank j < 729*rank i

theorem crossing {i j : Nat} (hi : Inside i) (hj : ¬Inside j)
    (bound : 2*j+1 < 729*(2*i+1)) : Down i j := by
  unfold Down rank
  rw [if_neg hj, if_pos hi]
  omega

theorem lower {i j : Nat} (h : Down i j) : rank j < rank i := by
  unfold Down at h
  omega

theorem trans {i j k : Nat} (h : Down i j) (g : Down j k) : Down i k := by
  unfold Down at *
  omega

theorem wellFounded : WellFounded (fun j i => Down i j) :=
  Subrelation.wf (fun h => lower h) (measure rank).wf

def Local (i : Nat) : Prop :=
  ∀ j, U j → j%32≠3 → ¬Inside j → Down i j → Transfer j

def Sources : Prop :=
  ∀ j, P53Weighted.Need j → j%32≠3 → j%2048≠341 → j%2048≠1075 → Transfer j

theorem ofSources (src : Sources) (i : Nat) : Local i :=
  fun j hu n3 out _ => src j hu.1 n3 (fun h => out (.inl h)) (fun h => out (.inr h))

theorem pay {i di : Nat} (t : Nat) (ih : Local (i+di*t)) (hi : Inside (i+di*t))
    (b db : Nat) (ok : P53N17.Allowed b db)
    (sep : b%Nat.gcd db 2048 ≠ 1075%Nat.gcd db 2048)
    (h0 : 2*b+1<729*(2*i+1)) (h1 : db≤729*di) :
    Transfer (b+db*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  have hf := P53Flex.affineFlex b db t safe
  have out : ¬Inside (b+db*t) :=
    fun h => h.elim (P53Three.affineAvoid n341) (P53Three.affineAvoid sep)
  have slope := Nat.mul_le_mul_right t h1
  rw [Nat.mul_assoc 729 di t] at slope
  have bound : 2*(b+db*t)+1 < 729*(2*(i+di*t)+1) := by omega
  by_cases ng : Fusion701Pruned.NeighborGuard (b+db*t)
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct (b+db*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+db*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih _ (P53Flex.uOfFlex hf ng direct fav) (P53Three.affineAvoid n3)
    out (crossing hi out bound)

end P53Pair
