import Mer507Core
import Mer504

namespace Mer507
open TerrasClock (orbit orbit_add)
open CollatzCharacterBridge.CoberturaInverted (converges_shift)
open Mer389 (Least)
open Mer498 (t1 t2 span)

theorem stays {N : Nat} (least : Least N) (s : Nat) : N≤orbit N s := by
  apply Nat.le_of_not_gt
  intro small
  exact least.bad ((converges_shift N s).mp
    (least.below _ (Mer504.positive least.pos s) small))

theorem later {N M : Nat} (least : Least N) (hk : 10000≤N.log2) (hm : 24000≤M) :
    let h := height N
    Mer494.bad M (t1 M h) (orbit N N.log2)=true ∨
    Mer494.bad M (t2 M h) (orbit N (N.log2+t1 M h))=true := by
  have up := stays least N.log2
  obtain ⟨p,l,a,_,good⟩ := balance M least.pos up
  have miss : N.log2 ≤ (orbit (lifted N) (span M (height N))).log2 := by
    apply (Nat.le_log2 (Nat.ne_of_gt (Mer504.positive p _))).mpr
    apply Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt least.pos))
    rw [span,orbit_add,orbit_add,a,← orbit_add,← orbit_add]
    exact stays least _
  have g := Mer506.later hm hk (bounds least.pos up).2 p l good miss
  rw [orbit_add (lifted N),a,← orbit_add] at g
  exact g

end Mer507
