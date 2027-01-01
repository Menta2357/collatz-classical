import ShadowRankHighComplete
import ShadowHistoricalCleanFrontier
namespace ShadowHistoricalAllEvenFrontier
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (Supported minH)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailEvenCleanDirect (Clean BoundedClean)
open ShadowHistoricalCleanFrontier (Dirty)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def Covered (j : Nat) : Prop := ShadowHistoricalEvenAtlas.Covered j ∨ (j%2=0 ∧ j%3≠2)
theorem even (j : Nat) (h : Covered j) : j%2=0 := by
  rcases h with h | ⟨ev, _⟩
  · exact ShadowHistoricalEvenAtlas.even j h
  · exact ev

theorem bounded (j : Nat) (h : Covered j) : BoundedClean (2^212) j := by
  rcases h with h | ⟨ev, tern⟩
  · exact ShadowRank1AtlasComplete.mono (2^86) (2^212) _ (by decide)
      (ShadowHistoricalEvenAtlas.bounded j h)
  · by_cases four : j%4=0
    · exact ShadowRank1AtlasComplete.mono (2^150) (2^212) _ (by decide)
        (ShadowRank1AtlasComplete.rank1 j four tern)
    · by_cases eight : j%8=2
      · exact ShadowRank1AtlasComplete.mono (2^196) (2^212) _ (by decide)
          (ShadowRank2AtlasComplete.bounded j eight (by omega))
      · exact ShadowRankHighComplete.bounded j (by omega) tern

def Frontier (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ ¬Covered j ∧ j%36864≠12526 ∧ ¬16384∣j+2 ∧
    (Dirty j ∨ (Clean j ∧ (TailCleanLast54.Prior j ∨ j%54=9)))

theorem reduce (B outer : Nat) (hb : 739≤B) (get : Get outer)
    (h : ShadowHistoricalCleanFrontier.Frontier (B*2^284) outer) : Frontier B outer := by
  obtain ⟨j,s,bad,_,nr,nd,front⟩ := h
  by_cases hit : Covered j
  · have s' : Slack ((B*2^36)*(2^36*2^212)) outer j := by
      have eq : (B*2^36)*(2^36*2^212)=B*2^284 := by omega
      rw [eq]
      exact s
    obtain ⟨k,cl,sl,b,st⟩ := TailCleanLast54.fromEven B (2^212) outer j hb get s'
      (bounded j hit) bad
    have kn : ¬Covered k := fun h => by
      have ev := even k h
      have odd := cl.1
      omega
    refine ⟨k,sl,b,kn,?_,?_,Or.inr ⟨cl,st⟩⟩
    · have odd := cl.1
      omega
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      have odd := cl.1
      omega
  · have sl : Slack B outer j := by
      unfold Slack at *
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (by omega)) s
    exact ⟨j,sl,bad,hit,nr,nd,front⟩

theorem fusion (root q i w u r v h z b : Nat) (hq : 80≤q) (he : 2*(b+551)≤q+2)
    (hb : 30≤b) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) (get : Get root) (bad : ¬Transfer root) :
    Frontier (2^b) root := by
  have B : 739≤(2:Nat)^b := Nat.le_trans (by decide : 739≤2^30) (Nat.pow_le_pow_right (by decide) hb)
  apply reduce _ _ B get
  rw [←Nat.pow_add]
  exact ShadowHistoricalCleanFrontier.fusion root q i w u r v h z (b+284)
    hq (by omega) (by omega) hi hs hu hv hh nform yform endform get bad
theorem evenExcluded (B outer : Nat) (h : Frontier B outer) :
    ∃ j, Slack B outer j ∧ ¬Transfer j ∧ (j%2=1 ∨ j%3=2) := by
  obtain ⟨j,s,bad,no,_⟩ := h
  refine ⟨j,s,bad,?_⟩
  by_cases ev : j%2=0
  · by_cases tern : j%3=2
    · exact Or.inr tern
    · exact (no (Or.inr ⟨ev,tern⟩)).elim
  · exact Or.inl (by omega)
end ShadowHistoricalAllEvenFrontier
