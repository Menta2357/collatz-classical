import MemoryExcess
namespace MemoryRecord
open TerrasClock (orbit)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem test16 : inspectPath 7281 48427561 19 = true := by decide +kernel
theorem direct16 : orbit 48427561 85=11095 ∧ finish 7281 11095 := by decide +kernel
theorem at45 : orbit 48427561 27=5177279 ∧
    seek 5177279 5177279 23 = none ∧
    seek 5177279 5177279 24 = some 4427929 ∧ 24 ≤ budget 5177279 := by decide +kernel
theorem test10 : inspectPath 113 33215 52 = true := by decide +kernel
theorem test4 : inspectPath 1 91 59 = true := by decide +kernel
end MemoryRecord
