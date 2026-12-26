import ShadowOrientedNegativeSeed214
namespace ShadowOrientedNegativeSeed214Sample
open ShadowOrientedNegativeSeed214
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 256).map (fun i => 1+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (rp : 0<r) (rh : r≤256) : check r=true := by
  apply List.all_eq_true.mp ok r
  unfold rows
  apply List.mem_map.mpr
  exact ⟨r-1,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedNegativeSeed214Sample
