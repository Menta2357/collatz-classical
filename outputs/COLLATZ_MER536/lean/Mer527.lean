import Mer527Core
import Mer507

namespace Mer527
open TerrasClock Mer498
open Mer389 (Least)

theorem later {N M : Nat} (least : Least N) (hk : 740≤N.log2) (hm : 24000≤M) :
    let h := Mer507.height N
    (M+2)*t1 M h < 2*M*oddCount (orbit N N.log2) (t1 M h) ∨
    (M+2)*t2 M h < 2*M*oddCount (orbit N (N.log2+t1 M h)) (t2 M h) := by
  have hn : 2048≤N := (Nat.le_log2 (Nat.ne_of_gt least.pos)).mp
    (show 11≤N.log2 by omega)
  exact positive hn (Mer507.stays least) hk hm

end Mer527
