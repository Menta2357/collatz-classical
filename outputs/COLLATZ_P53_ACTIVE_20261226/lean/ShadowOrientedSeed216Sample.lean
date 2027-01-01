import ShadowOrientedSeed216
namespace ShadowOrientedSeed216Sample
open ShadowOrientedSeed216
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
def rows : List Nat := List.range 128
theorem ok : rows.all check=true := by decide +kernel
end ShadowOrientedSeed216Sample
