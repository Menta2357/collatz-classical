import ShadowOdd8191High
namespace ShadowOdd15And45
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
def u15 (j : Nat) := 15+32*j
def m15 (j : Nat) := 94+192*j
def n15 (j : Nat) := 4546+9216*j
def u45 (j : Nat) := 45+196608*j
def m45 (j : Nat) := 1098+4718592*j

theorem book1 (j : Nat) : orbit (X (u15 j)) 1 = orbit (X (m15 j)) 2 := by
  have H := meet_sound ⟨47,96⟩ 1 ⟨284,576⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (u15 j)=47+96*j by unfold X u15; omega,
      show X (m15 j)=284+576*j by unfold X m15; omega]
  exact H

theorem book2 (j : Nat) : orbit (Y (m15 j)) 0 = orbit (X (n15 j)) 4 := by
  have H := meet_sound ⟨2558,5184⟩ 0 ⟨13640,27648⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (m15 j)=2558+5184*j by unfold Y m15; omega,
      show X (n15 j)=13640+27648*j by unfold X n15; omega]
  exact H

theorem book3 (j : Nat) : orbit (Y (n15 j)) 10 = orbit (Y (u15 j)) 5 := by
  have H := meet_sound ⟨122762,248832⟩ 10 ⟨425,864⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (n15 j)=122762+248832*j by unfold Y n15; omega,
      show Y (u15 j)=425+864*j by unfold Y u15; omega]
  exact H

theorem book4 (j : Nat) : orbit (X (u45 j)) 1 = orbit (X (m45 j)) 4 := by
  have H := meet_sound ⟨137,589824⟩ 1 ⟨3296,14155776⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (u45 j)=137+589824*j by unfold X u45; omega,
      show X (m45 j)=3296+14155776*j by unfold X m45; omega]
  exact H

theorem book5 (j : Nat) : orbit (Y (m45 j)) 8 = orbit (Y (u45 j)) 5 := by
  have H := meet_sound ⟨29666,127401984⟩ 8 ⟨1235,5308416⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show Y (m45 j)=29666+127401984*j by unfold Y m45; omega,
      show Y (u45 j)=1235+5308416*j by unfold Y u45; omega]
  exact H

private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached

theorem paid15 (j : Nat) (pm : Transfer (m15 j)) (pn : Transfer (n15 j)) : Transfer (u15 j) := by
  intro hx
  have hm := pm (transport (book1 j) hx)
  have hn := pn (transport (book2 j) hm)
  exact transport (book3 j) hn

theorem paid45 (j : Nat) (pm : Transfer (m45 j)) : Transfer (u45 j) := by
  intro hx
  exact transport (book5 j) (pm (transport (book4 j) hx))

theorem bounded15 (j : Nat) : BoundedClean (2^215) (u15 j) := by
  intro pay
  apply paid15
  · apply ShadowRankHighComplete.bounded _ (by unfold m15; omega) (by unfold m15; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold m15 u15; omega))
  · apply ShadowRank2AtlasComplete.bounded _ (by unfold n15; omega) (by unfold n15; omega)
    intro k cl bound
    exact pay k cl (Nat.le_trans bound (by unfold n15 u15; omega))

theorem bounded45 (j : Nat) : BoundedClean (2^201) (u45 j) := by
  intro pay
  apply paid45
  apply ShadowRank2AtlasComplete.bounded _ (by unfold m45; omega) (by unfold m45; omega)
  intro k cl bound
  exact pay k cl (Nat.le_trans bound (by unfold m45 u45; omega))

theorem residue15 (a : Nat) (r : a%32=15) : BoundedClean (2^215) a := by
  rw [show a=u15 (a/32) by unfold u15; omega]
  exact bounded15 _

theorem residue45 (a : Nat) (r : a%196608=45) : BoundedClean (2^201) a := by
  rw [show a=u45 (a/196608) by unfold u45; omega]
  exact bounded45 _
end ShadowOdd15And45
