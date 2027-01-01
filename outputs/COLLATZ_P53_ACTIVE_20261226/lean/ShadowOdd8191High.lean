import ShadowHistoricalAllEvenFrontier
namespace ShadowOdd8191High
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
def u (j : Nat) := 63+64*j
def m (j : Nat) := 382+384*j
def n (j : Nat) := 3444+3456*j

theorem book1 (j : Nat) : orbit (X (u j)) 1 = orbit (X (m j)) 2 := by
  have H := meet_sound ⟨191,192⟩ 1 ⟨1148,1152⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (u j)=191+192*j by unfold X u; omega,
      show X (m j)=1148+1152*j by unfold X m; omega]
  exact H
theorem book2 (j : Nat) : Y (m j) = X (n j) := by unfold Y X m n; omega
theorem book3 (j : Nat) : orbit (Y (n j)) 7 = orbit (Y (u j)) 6 := by
  have H := meet_sound ⟨93008,93312⟩ 7 ⟨1721,1728⟩ 6 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (n j)=93008+93312*j by unfold Y n; omega,
      show Y (u j)=1721+1728*j by unfold Y u; omega]
  exact H
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem paid (j : Nat) (pm : Transfer (m j)) (pn : Transfer (n j)) : Transfer (u j) := by
  intro hx
  have hm := pm (transport (book1 j) hx)
  rw [book2] at hm
  exact transport (book3 j) (pn hm)
theorem boundedClean (j : Nat) : BoundedClean (2^215) (u j) := by
  intro pay
  apply paid
  · apply ShadowRankHighComplete.bounded _ (by unfold m; omega) (by unfold m; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold m u; omega))
  · apply ShadowRank1AtlasComplete.rank1 _ (by unfold n; omega) (by unfold n; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold n u; omega))
theorem high (a : Nat) (div : 64∣a+1) : BoundedClean (2^215) a := by
  obtain ⟨k,hk⟩ := div
  rw [show a=u (k-1) by unfold u; omega]
  exact boundedClean (k-1)
end ShadowOdd8191High
