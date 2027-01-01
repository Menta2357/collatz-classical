import ShadowOrientedSeed216Batch04
namespace ShadowOrientedSeed216Batch05
open ShadowOrientedSeed216
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 256).map (fun i => 1152+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (hr : r<1408) : check r=true := by
  by_cases low : r<1152
  ·
    exact ShadowOrientedSeed216Batch04.covered r low
  · apply List.all_eq_true.mp ok r
    unfold rows
    apply List.mem_map.mpr
    exact ⟨r-1152,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedSeed216Batch05
