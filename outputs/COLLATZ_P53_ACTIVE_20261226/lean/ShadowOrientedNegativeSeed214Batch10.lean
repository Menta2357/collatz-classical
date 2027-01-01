import ShadowOrientedNegativeSeed214Batch09
namespace ShadowOrientedNegativeSeed214Batch10
open ShadowOrientedNegativeSeed214
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 512).map (fun i => 4865+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (rp : 0<r) (rh : r≤5376) : check r=true := by
  by_cases low : r<4865
  · exact ShadowOrientedNegativeSeed214Batch09.covered r rp (by omega)
  · apply List.all_eq_true.mp ok r
    unfold rows
    apply List.mem_map.mpr
    exact ⟨r-4865,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedNegativeSeed214Batch10
