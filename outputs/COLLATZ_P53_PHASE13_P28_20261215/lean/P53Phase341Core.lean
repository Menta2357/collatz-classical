import P53N17Local

namespace P53Phase341

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)
open P53N17 (Allowed)

set_option maxHeartbeats 3000000

/-- A rank for crossings out of one designated congruence class.
    It is not asserted to decrease for arbitrary subsequent transitions. -/
def sectorRank (m r i : Nat) : Nat :=
  (if i%m=r then 4096 else 1)*(2*i+1)

theorem crossing {m r i j : Nat} (hi : i%m=r) (hj : j%m≠r)
    (bound : 2*j+1 < 729*(2*i+1)) :
    4096 * sectorRank m r j < 729 * sectorRank m r i := by
  unfold sectorRank
  rw [if_neg hj, if_pos hi]
  omega

theorem lower {m r i j : Nat}
    (h : 4096 * sectorRank m r j < 729 * sectorRank m r i) :
    sectorRank m r j < sectorRank m r i := by omega

/-- The comparison index i never changes during a chain. -/
def Local (i : Nat) : Prop :=
  ∀ j, U j → j%32 ≠ 3 → j%2048 ≠ 341 →
    4096 * sectorRank 2048 341 j < 729 * sectorRank 2048 341 i → Transfer j

/-- Independent exterior interface, with all of phase 341 absent. -/
def Sources : Prop :=
  ∀ j, P53Weighted.Need j → j%32 ≠ 3 → j%2048 ≠ 341 → Transfer j

theorem ofSources (src : Sources) (i : Nat) : Local i :=
  fun j hu n3 n341 _ => src j hu.1 n3 n341

theorem pay {i di : Nat} (t : Nat) (ih : Local (i+di*t))
    (hi : (i+di*t)%2048=341) (b db : Nat) (ok : Allowed b db)
    (h0 : 2*b+1<729*(2*i+1)) (h1 : db≤729*di) :
    Transfer (b+db*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  have hf := P53Flex.affineFlex b db t safe
  have off : (b+db*t)%2048 ≠ 341 := P53Three.affineAvoid n341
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
    off (crossing hi off bound)

end P53Phase341
