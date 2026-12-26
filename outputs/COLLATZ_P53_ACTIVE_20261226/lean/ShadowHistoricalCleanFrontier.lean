import ShadowHistoricalEvenFrontier
namespace ShadowHistoricalCleanFrontier
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (Supported minH)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailEvenCleanDirect (Clean)
open ShadowHistoricalEvenAtlas (Covered)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def Dirty (j : Nat) : Prop :=
  j%2=0 ∨ j%3=2 ∨ j%8192=8191 ∨ j%32=15 ∨ j%196608=45
def Frontier (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ ¬Covered j ∧ j%36864≠12526 ∧ ¬16384∣j+2 ∧
    (Dirty j ∨ (Clean j ∧ (TailCleanLast54.Prior j ∨ j%54=9)))

theorem reduce (B outer : Nat) (hb : 739≤B) (get : Get outer)
    (h : ShadowHistoricalEvenFrontier.Frontier (B*2^36) outer) : Frontier B outer := by
  obtain ⟨j,s,bad,notCovered,nr,nd,_⟩ := h
  by_cases cl : Clean j
  · obtain ⟨k,cl',sl,b,st⟩ := TailCleanLast54.reduce B outer j hb get cl s bad
    have kn : ¬Covered k := fun h => by
      have ev := ShadowHistoricalEvenAtlas.even k h
      have odd := cl'.1
      omega
    refine ⟨k,sl,b,kn,?_,?_,Or.inr ⟨cl',st⟩⟩
    · have odd := cl'.1
      omega
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      have odd := cl'.1
      omega
  · have dirty : Dirty j := by
      apply Classical.byContradiction
      intro h
      simp only [Dirty,not_or] at h
      exact cl ⟨by omega,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
    have sl : Slack B outer j := by
      unfold Slack at *
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (by omega)) s
    exact ⟨j,sl,bad,notCovered,nr,nd,Or.inl dirty⟩

theorem fusion (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+267)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    Frontier (2^b) root := by
  have B : 739≤(2:Nat)^b := Nat.le_trans (by decide : 739≤2^30) (Nat.pow_le_pow_right (by decide) hb)
  apply reduce _ _ B get
  rw [←Nat.pow_add]
  exact ShadowHistoricalEvenFrontier.fusion root q i w u r v h z (b+36)
    hq (by omega) (by omega) hi hs hu hv hh nform yform endform get bad
end ShadowHistoricalCleanFrontier
