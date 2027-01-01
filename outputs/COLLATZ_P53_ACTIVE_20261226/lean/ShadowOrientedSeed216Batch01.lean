import ShadowOrientedSeed216Sample
namespace ShadowOrientedSeed216Batch01
open ShadowOrientedSeed216
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
def rows : List Nat := (List.range 256).map (fun i => 128+i)
theorem ok : rows.all check=true := by decide +kernel
theorem covered (r : Nat) (hr : r<384) : check r=true := by
  by_cases low : r<128
  ·
    exact List.all_eq_true.mp ShadowOrientedSeed216Sample.ok r (List.mem_range.mpr low)
  · apply List.all_eq_true.mp ok r
    unfold rows
    apply List.mem_map.mpr
    exact ⟨r-128,List.mem_range.mpr (by omega),by omega⟩
end ShadowOrientedSeed216Batch01
