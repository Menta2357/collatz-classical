import CentralDomain
import Centro48
import CollatzResidualBase0Rank0P53Phase1107Nine
import FrontierS1

namespace CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open NineCRT (origin Tri)
open CentralDomain (Central Cut48 FullTri)
open Salida545875 (Pending Restricted)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- The only pointwise induction hypothesis used after K2's nine-class cut.
def LiveNow (i : Nat) := Pending i ∧ ¬ NineCRT.Cut i
def Below (i : Nat) := ∀ j, LiveNow j → NewDown i j → Transfer j
def Rest (P : Nat → Prop) := ∀ i, LiveNow i → ¬P i → Transfer i

-- Restore only indices already strictly below the same original i.
theorem below (i : Nat) (ih : Below i) : Restricted i := by
  have aux : ∀ n : Nat, ∀ j, newRank j=n → Pending j → NewDown i j → Transfer j := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec j eq pj ij
    by_cases removed : NineCRT.Cut j
    · apply Nine1107Complete.pay j removed
      intro k pk jk
      unfold NewDown at ij jk
      exact rec _ (by omega : newRank k<n) k rfl pk (by unfold NewDown; omega)
    · exact ih j ⟨pj,removed⟩ ij
  exact fun j pj ij => aux _ j rfl pj ij

def W (u : Nat) := 155651007826727 + 385610460475392*u
def J (u : Nat) := 3320554833636819 + 8226356490141696*u
def K (u : Nat) := 14592281983755 + 36150980669568*u

-- No residue assumption, even on the ternary coordinate, for the middle implication.
theorem middle (u : Nat) (ih : Below (origin u)) :
    Converges (81*W u-109) → Converges (W u) := by
  have h := below _ ih
  have ea : origin u = 88448257512461395+219122084616339456*u := by
    unfold origin NineCRT.idx
    omega
  rw [ea] at h
  have j : Transfer (J u) := GapSkewFast103.paid _ _ 3320554833636819 8226356490141696 u h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have k : Transfer (K u) := GapSkewFast103.paid _ _ 14592281983755 36150980669568 u h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have l := shift_meet ⟨12607731633964778,31234447298506752⟩ 11
    (xp ⟨3320554833636819,8226356490141696⟩) 17 (by decide +kernel) u
  have c := shift_meet (yp ⟨3320554833636819,8226356490141696⟩) 15
    (xp ⟨14592281983755,36150980669568⟩) 4 (by decide +kernel) u
  have r := shift_meet (yp ⟨14592281983755,36150980669568⟩) 0
    ⟨155651007826727,385610460475392⟩ 5 (by decide +kernel) u
  rw [xp_at] at l
  rw [yp_at,xp_at] at c
  rw [yp_at] at r
  rw [show 81*W u-109 = 12607731633964778+31234447298506752*u by unfold W; omega]
  exact fun hx => r (k (c (j (l hx))))

-- The outer reductions have exactly three ternary guards.
theorem allTri (u : Nat) (hu : Tri u) (ih : Below (origin u)) : Transfer (origin u) := by
  have h := below _ ih
  rcases (CentralDomain.exactTri u).mp hu with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · rw [show origin (6+9*t) = 1403180765210498131+1972098761547055104*t by unfold origin NineCRT.idx; omega] at h ⊢
    exact Centro48.route_0_3 t h
  · rw [show origin (11+27*t) = 2498791188292195411+5916296284641165312*t by unfold origin NineCRT.idx; omega] at h ⊢
    exact Centro48.route_0_26 t h
  · rw [show origin (27+81*t) = 6004744542153626707+17748888853923495936*t by unfold origin NineCRT.idx; omega] at h ⊢
    exact Centro48.route_0_60 t h

theorem fortyEight (i : Nat) (hi : Cut48 i) :
    LiveNow i ∧ (Below i → Transfer i) := by
  have hn := CentralDomain.separate i hi
  obtain ⟨u,ht,_,rfl⟩ := hi
  exact ⟨⟨Nine1107Complete.pending u,hn⟩,allTri u ht⟩

theorem reduce (P : Nat → Prop) (hP : ∀ i, P i → FullTri i) : Remaining0 ↔ Rest P := by
  refine ⟨fun rem i live _ => rem i live.1 live.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : P i
    · obtain ⟨u,ht,rfl⟩ := hP _ hit
      apply allTri u ht
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

theorem remaining_iff48 : Remaining0 ↔ Rest Cut48 := by
  apply reduce
  rintro i ⟨u,ht,_,eq⟩
  exact ⟨u,ht,eq⟩

theorem remaining_iffTri : Remaining0 ↔ Rest FullTri := reduce _ (fun _ p => p)

theorem fresh :
    Cut48 43858907538810168955987 ∧ LiveNow 43858907538810168955987 ∧
    ¬Nine1107Complete.Combined 43858907538810168955987 := by
  obtain ⟨hn,hp,_,_,he⟩ := FrontierS1.strict
  refine ⟨⟨200157,?_,?_,rfl⟩,⟨hp,hn⟩,?_⟩
  · unfold Tri NineCRT.idx
    decide +kernel
  · apply (CentralDomain.exactTags _).mpr
    unfold NineCRT.D
    decide +kernel
  · exact fun h => h.elim he hn

end CentralBridge
