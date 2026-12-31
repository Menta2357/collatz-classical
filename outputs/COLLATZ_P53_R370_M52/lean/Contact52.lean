import TerrasClock
namespace MCycle
open TerrasClock (orbit)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem contact52 :
    orbit (3*500399958596721+2) 52=1 ∧ orbit (27*500399958596721+20) 542=1 :=
  by decide +kernel
end MCycle
