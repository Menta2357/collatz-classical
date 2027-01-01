import ShadowOrientedPositiveShiftBatch3
namespace ShadowOrientedPositiveShiftBatch4
open ShadowOrientedPositiveShiftV2 ShadowOrientedPositiveShiftSafeV2 ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
def rows : List ShiftRow := [
  ⟨2929,67,34,66,67,false⟩,
  ⟨8073,67,33,66,67,false⟩,
  ⟨1946,68,35,67,68,false⟩,
  ⟨2929,68,35,68,67,true⟩,
  ⟨5309,68,34,67,68,false⟩,
  ⟨8073,68,34,68,67,true⟩,
  ⟨1946,69,36,69,68,true⟩,
  ⟨5309,69,35,69,68,true⟩,
  ⟨7073,70,35,69,70,false⟩,
  ⟨7081,70,35,69,70,false⟩,
  ⟨7241,70,35,69,70,false⟩,
  ⟨7073,71,36,71,70,true⟩,
  ⟨7081,71,36,71,70,true⟩,
  ⟨7241,71,36,71,70,true⟩,
  ⟨1047,72,38,71,72,false⟩,
  ⟨1047,73,39,73,72,true⟩,
  ⟨2165,84,45,83,84,false⟩,
  ⟨2165,85,46,85,84,true⟩,
  ⟨7223,105,57,104,105,false⟩,
  ⟨7223,106,58,106,105,true⟩,
  ⟨6751,116,64,115,116,false⟩,
  ⟨6751,117,65,117,116,true⟩
]
theorem ok : rows.all (fun s => valid s && safe s)=true := by decide +kernel
theorem exclude (s : ShiftRow) (hs : s∈rows) (n c : Nat) (hc : c%2=1) (rev : Bool) :
    ¬WMin ((root s).at (4^n*c)) rev := by
  have H := List.all_eq_true.mp ok s hs
  simp only [Bool.and_eq_true] at H
  exact excludeRow s H.1 H.2 n c hc rev
end ShadowOrientedPositiveShiftBatch4
