import ShadowHistoricalAllEvenFrontier
namespace ShadowTernaryThreeSourceCut
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
def u (j : Nat) := 191+192*j
def m (j : Nat) := 8746+8748*j
def z (j : Nat) := 73716+73728*j
def n (j : Nat) := 24571+24576*j

theorem book1 (j : Nat) : orbit (X (u j)) 6 = orbit (X (m j)) 2 := by
  have H := meet_sound ⟨575,576⟩ 6 ⟨26240,26244⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (u j)=575+576*j by unfold X u; omega,
      show X (m j)=26240+26244*j by unfold X m; omega]
  exact H

theorem book2 (j : Nat) : orbit (Y (m j)) 0 = orbit (X (z j)) 11 := by
  have H := meet_sound ⟨236162,236196⟩ 0 ⟨221150,221184⟩ 11 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (m j)=236162+236196*j by unfold Y m; omega,
      show X (z j)=221150+221184*j by unfold X z; omega]
  exact H

theorem book3 (j : Nat) : orbit (Y (z j)) 7 = orbit (X (n j)) 7 := by
  have H := meet_sound ⟨1990352,1990656⟩ 7 ⟨73715,73728⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (z j)=1990352+1990656*j by unfold Y z; omega,
      show X (n j)=73715+73728*j by unfold X n; omega]
  exact H

theorem book4 (j : Nat) : orbit (Y (n j)) 10 = orbit (9*u j+8) 3 := by
  have H := meet_sound ⟨663437,663552⟩ 10 ⟨1727,1728⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (n j)=663437+663552*j by unfold Y n; omega,
      show 9*u j+8=1727+1728*j by unfold u; omega]
  exact H

private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached

theorem paid (j : Nat) (pm : Transfer (m j)) (pz : Transfer (z j)) (pn : Transfer (n j)) :
    Converges (X (u j)) → Converges (9*u j+8) := by
  intro hx
  have hm := pm (transport (book1 j) hx)
  have hz := pz (transport (book2 j) hm)
  have hn := pn (transport (book3 j) hz)
  exact transport (book4 j) hn

theorem boundedNZ (j : Nat)
    (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*u j+1) → Transfer i) :
    Converges (X (u j)) → Converges (9*u j+8) := by
  apply paid
  · exact pay _ (by unfold m; omega) (by unfold m u; omega)
  · exact pay _ (by unfold z; omega) (by unfold z u; omega)
  · exact pay _ (by unfold n; omega) (by unfold n u; omega)

theorem boundedClean (j : Nat)
    (pay : ∀ i, Clean i → 2*i+1≤2^218*(2*u j+1) → Transfer i) :
    Converges (X (u j)) → Converges (9*u j+8) := by
  apply paid
  · apply ShadowHistoricalAllEvenFrontier.bounded _ (Or.inr ⟨by unfold m; omega, by unfold m; omega⟩)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold m u; omega))
  · apply ShadowRank1AtlasComplete.rank1 _ (by unfold z; omega) (by unfold z; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold z u; omega))
  · exact pay _ (by unfold Clean n; omega) (by unfold n u; omega)

theorem high (a : Nat) (div : 192∣a+1)
    (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*a+1) → Transfer i) :
    Converges (X a) → Converges (9*a+8) := by
  obtain ⟨k,hk⟩ := div
  have eq : a=u (k-1) := by unfold u; omega
  rw [eq] at pay ⊢
  exact boundedNZ (k-1) pay
end ShadowTernaryThreeSourceCut
