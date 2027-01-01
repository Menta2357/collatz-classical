import ShadowOrientedSeed216Batch05
namespace ShadowOrientedSeed216Batch06
open ShadowOrientedSeed216
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 256).map (fun i => 1408+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (hr : r<1664) : check r=true := by
  by_cases low : r<1408
  ·
    exact ShadowOrientedSeed216Batch05.covered r low
  · apply List.all_eq_true.mp ok r
    unfold rows
    apply List.mem_map.mpr
    exact ⟨r-1408,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedSeed216Batch06
