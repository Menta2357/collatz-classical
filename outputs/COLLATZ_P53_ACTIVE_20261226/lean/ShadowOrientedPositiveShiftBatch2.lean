import ShadowOrientedPositiveShiftBatch1
namespace ShadowOrientedPositiveShiftBatch2
open ShadowOrientedPositiveShiftV2 ShadowOrientedPositiveShiftSafeV2 ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
def rows : List ShiftRow := [
  ⟨4201,48,22,48,47,true⟩,
  ⟨8101,48,21,47,48,false⟩,
  ⟨2703,49,23,49,48,true⟩,
  ⟨8101,49,22,49,48,true⟩,
  ⟨3598,50,23,49,50,false⟩,
  ⟨2447,51,24,50,51,false⟩,
  ⟨3598,51,24,51,50,true⟩,
  ⟨7269,51,23,50,51,false⟩,
  ⟨7469,51,23,50,51,false⟩,
  ⟨2447,52,25,52,51,true⟩,
  ⟨4814,52,24,51,52,false⟩,
  ⟨4981,52,24,51,52,false⟩,
  ⟨7269,52,24,52,51,true⟩,
  ⟨7469,52,24,52,51,true⟩,
  ⟨4814,53,25,53,52,true⟩,
  ⟨4981,53,25,53,52,true⟩,
  ⟨2126,54,26,53,54,false⟩,
  ⟨2175,54,26,53,54,false⟩,
  ⟨6397,54,25,53,54,false⟩,
  ⟨6437,54,25,53,54,false⟩,
  ⟨2126,55,27,55,54,true⟩,
  ⟨2175,55,27,55,54,true⟩
]
theorem ok : rows.all (fun s => valid s && safe s)=true := by decide +kernel
theorem exclude (s : ShiftRow) (hs : s∈rows) (n c : Nat) (hc : c%2=1) (rev : Bool) :
    ¬WMin ((root s).at (4^n*c)) rev := by
  have H := List.all_eq_true.mp ok s hs
  simp only [Bool.and_eq_true] at H
  exact excludeRow s H.1 H.2 n c hc rev
end ShadowOrientedPositiveShiftBatch2
