import ShadowTernaryBoundedReduction
namespace ShadowTernaryHighTwoSources
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
def u (j : Nat) := 23+24*j
def m (j : Nat) := 760+768*j
def n (j : Nat) := 1140+1152*j

theorem book1 (j : Nat) : orbit (X (u j)) 1 = orbit (X (m j)) 6 := by
  have H := meet_sound ⟨71,72⟩ 1 ⟨2282,2304⟩ 6 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (u j)=71+72*j by unfold X u; omega,
      show X (m j)=2282+2304*j by unfold X m; omega]
  exact H
theorem book2 (j : Nat) : orbit (Y (m j)) 8 = orbit (X (n j)) 7 := by
  have H := meet_sound ⟨20540,20736⟩ 8 ⟨3422,3456⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (m j)=20540+20736*j by unfold Y m; omega,
      show X (n j)=3422+3456*j by unfold X n; omega]
  exact H
theorem book3 (j : Nat) : orbit (Y (n j)) 7 = orbit (Y (u j)) 3 := by
  have H := meet_sound ⟨30800,31104⟩ 7 ⟨641,648⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (n j)=30800+31104*j by unfold Y n; omega,
      show Y (u j)=641+648*j by unfold Y u; omega]
  exact H

private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached

theorem paid (j : Nat) (pm : Transfer (m j)) (pn : Transfer (n j)) : Transfer (u j) := by
  intro hx
  exact transport (book3 j) (pn (transport (book2 j) (pm (transport (book1 j) hx))))

theorem boundedNZ (j : Nat)
    (pay : ∀ i, i%3≠2 → 2*i+1≤64*(2*u j+1) → Transfer i) : Transfer (u j) :=
  paid j (pay _ (by unfold m; omega) (by unfold m u; omega))
    (pay _ (by unfold n; omega) (by unfold n u; omega))

theorem boundedClean (j : Nat) : BoundedClean (2^156) (u j) := by
  intro pay
  apply paid
  · apply ShadowRank1AtlasComplete.rank1 _ (by unfold m; omega) (by unfold m; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold m u; omega))
  · apply ShadowRank1AtlasComplete.rank1 _ (by unfold n; omega) (by unfold n; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold n u; omega))

theorem high (a : Nat) (div : 24∣a+1)
    (pay : ∀ i, i%3≠2 → 2*i+1≤64*(2*a+1) → Transfer i) : Transfer a := by
  obtain ⟨k,hk⟩ := div
  have eq : a=u (k-1) := by unfold u; omega
  rw [eq] at pay ⊢
  exact boundedNZ (k-1) pay
end ShadowTernaryHighTwoSources
