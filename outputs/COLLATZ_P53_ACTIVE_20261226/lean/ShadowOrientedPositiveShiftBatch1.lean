import ShadowOrientedPositiveShiftBatch0V2
namespace ShadowOrientedPositiveShiftBatch1
open ShadowOrientedPositiveShiftV2 ShadowOrientedPositiveShiftSafeV2 ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
def rows : List ShiftRow := [
  ⟨767,43,20,42,43,false⟩,
  ⟨6842,43,18,42,43,false⟩,
  ⟨6902,43,18,42,43,false⟩,
  ⟨767,44,21,44,43,true⟩,
  ⟨1405,44,20,43,44,false⟩,
  ⟨1534,44,20,43,44,false⟩,
  ⟨6842,44,19,44,43,true⟩,
  ⟨6902,44,19,44,43,true⟩,
  ⟨1022,45,21,44,45,false⟩,
  ⟨1405,45,21,45,44,true⟩,
  ⟨1534,45,21,45,44,true⟩,
  ⟨1022,46,22,46,45,true⟩,
  ⟨2046,46,21,45,46,false⟩,
  ⟨6094,46,20,45,46,false⟩,
  ⟨1399,47,22,46,47,false⟩,
  ⟨2046,47,22,47,46,true⟩,
  ⟨4173,47,21,46,47,false⟩,
  ⟨4201,47,21,46,47,false⟩,
  ⟨6094,47,21,47,46,true⟩,
  ⟨1399,48,23,48,47,true⟩,
  ⟨2703,48,22,47,48,false⟩,
  ⟨4173,48,22,48,47,true⟩
]
theorem ok : rows.all (fun s => valid s && safe s)=true := by decide +kernel
theorem exclude (s : ShiftRow) (hs : s∈rows) (n c : Nat) (hc : c%2=1) (rev : Bool) :
    ¬WMin ((root s).at (4^n*c)) rev := by
  have H := List.all_eq_true.mp ok s hs
  simp only [Bool.and_eq_true] at H
  exact excludeRow s H.1 H.2 n c hc rev
end ShadowOrientedPositiveShiftBatch1
