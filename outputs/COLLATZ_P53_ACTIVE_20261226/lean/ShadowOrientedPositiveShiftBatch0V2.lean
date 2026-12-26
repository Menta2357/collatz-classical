import ShadowOrientedPositiveShiftSafeV2
namespace ShadowOrientedPositiveShiftBatch0V2
open ShadowOrientedPositiveShiftV2 ShadowOrientedPositiveShiftSafeV2 ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
def rows : List ShiftRow := [
  ⟨5048,33,12,32,33,false⟩,
  ⟨373,34,15,33,34,false⟩,
  ⟨1082,34,14,33,34,false⟩,
  ⟨1102,34,14,33,34,false⟩,
  ⟨5048,34,13,34,33,true⟩,
  ⟨373,35,16,35,34,true⟩,
  ⟨1082,35,15,35,34,true⟩,
  ⟨1102,35,15,35,34,true⟩,
  ⟨2003,35,14,34,35,false⟩,
  ⟨489,36,16,35,36,false⟩,
  ⟨2003,36,15,36,35,true⟩,
  ⟨4458,36,14,35,36,false⟩,
  ⟨4487,36,14,35,36,false⟩,
  ⟨489,37,17,37,36,true⟩,
  ⟨4458,37,15,37,36,true⟩,
  ⟨4487,37,15,37,36,true⟩,
  ⟨1993,38,16,37,38,false⟩,
  ⟨1993,39,17,39,38,true⟩,
  ⟨863,40,18,39,40,false⟩,
  ⟨2657,40,17,39,40,false⟩,
  ⟨863,41,19,41,40,true⟩,
  ⟨2657,41,18,41,40,true⟩
]
theorem ok : rows.all (fun s => valid s && safe s)=true := by decide +kernel
theorem exclude (s : ShiftRow) (hs : s∈rows) (n c : Nat) (hc : c%2=1) (rev : Bool) :
    ¬WMin ((root s).at (4^n*c)) rev := by
  have H := List.all_eq_true.mp ok s hs
  simp only [Bool.and_eq_true] at H
  exact excludeRow s H.1 H.2 n c hc rev
end ShadowOrientedPositiveShiftBatch0V2
