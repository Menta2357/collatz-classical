import ShadowOrientedNegativeSeed214Batch14
namespace ShadowOrientedNegativeSeed214Batch15
open ShadowOrientedNegativeSeed214
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 512).map (fun i => 7425+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (rp : 0<r) (rh : r≤7936) : check r=true := by
  by_cases low : r<7425
  · exact ShadowOrientedNegativeSeed214Batch14.covered r rp (by omega)
  · apply List.all_eq_true.mp ok r
    unfold rows
    apply List.mem_map.mpr
    exact ⟨r-7425,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedNegativeSeed214Batch15
