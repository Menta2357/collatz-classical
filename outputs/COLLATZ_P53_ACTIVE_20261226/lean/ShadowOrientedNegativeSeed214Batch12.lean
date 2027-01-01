import ShadowOrientedNegativeSeed214Batch11
namespace ShadowOrientedNegativeSeed214Batch12
open ShadowOrientedNegativeSeed214
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 512).map (fun i => 5889+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (rp : 0<r) (rh : r≤6400) : check r=true := by
  by_cases low : r<5889
  · exact ShadowOrientedNegativeSeed214Batch11.covered r rp (by omega)
  · apply List.all_eq_true.mp ok r
    unfold rows
    apply List.mem_map.mpr
    exact ⟨r-5889,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedNegativeSeed214Batch12
