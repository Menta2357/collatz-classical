import ShadowOrientedPositiveShiftBatch2
namespace ShadowOrientedPositiveShiftBatch3
open ShadowOrientedPositiveShiftV2 ShadowOrientedPositiveShiftSafeV2 ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
def rows : List ShiftRow := [
  ⟨4279,55,26,54,55,false⟩,
  ⟨6397,55,26,55,54,true⟩,
  ⟨6437,55,26,55,54,true⟩,
  ⟨4279,56,27,56,55,true⟩,
  ⟨629,57,29,56,57,false⟩,
  ⟨5687,57,27,56,57,false⟩,
  ⟨5709,57,27,56,57,false⟩,
  ⟨629,58,30,58,57,true⟩,
  ⟨5687,58,28,58,57,true⟩,
  ⟨5709,58,28,58,57,true⟩,
  ⟨559,60,31,59,60,false⟩,
  ⟨1678,60,30,59,60,false⟩,
  ⟨5055,60,29,59,60,false⟩,
  ⟨5109,60,29,59,60,false⟩,
  ⟨559,61,32,61,60,true⟩,
  ⟨1678,61,31,61,60,true⟩,
  ⟨5055,61,30,61,60,true⟩,
  ⟨5109,61,30,61,60,true⟩,
  ⟨6734,62,30,61,62,false⟩,
  ⟨6734,63,31,63,62,true⟩,
  ⟨5973,65,32,64,65,false⟩,
  ⟨5973,66,33,66,65,true⟩
]
theorem ok : rows.all (fun s => valid s && safe s)=true := by decide +kernel
theorem exclude (s : ShiftRow) (hs : s∈rows) (n c : Nat) (hc : c%2=1) (rev : Bool) :
    ¬WMin ((root s).at (4^n*c)) rev := by
  have H := List.all_eq_true.mp ok s hs
  simp only [Bool.and_eq_true] at H
  exact excludeRow s H.1 H.2 n c hc rev
end ShadowOrientedPositiveShiftBatch3
