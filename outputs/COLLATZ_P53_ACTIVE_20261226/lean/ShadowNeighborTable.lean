import ShadowLowBridge
namespace ShadowNeighborTable
open ShadowLowBridge
open Shadow17Books (c)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def row (i w : Nat) : Row := match i,w with
  | 0,1 => ⟨0,1,19,2,1,5,2,3,2,1⟩
  | 1,2 => ⟨1,2,29,2,1,7,3,5,2,1⟩
  | 2,4 => ⟨2,4,53,3,1,5,5,15,11,19⟩
  | 3,4 => ⟨3,4,71,3,1,7,5,5,2,19⟩
  | 4,3 => ⟨4,3,49,3,1,5,4,3,2,3⟩
  | 5,4 => ⟨5,4,77,4,2,7,5,29,71,17⟩
  | _,_ => ⟨0,0,0,0,0,0,0,0,0,0⟩

def Supported (i w : Nat) : Prop :=
  (i=0∧w=1)∨(i=1∧w=2)∨(i=2∧w=4)∨(i=3∧w=4)∨(i=4∧w=3)∨(i=5∧w=4)
def Bounds (i w : Nat) : Prop :=
  let r := row i w
  Valid r ∧ r.C=c i+2^w ∧ 2≤r.p ∧ r.p≤7 ∧
  1≤r.d ∧ r.d≤2 ∧ (r.B=5∨r.B=7) ∧ r.W=w+1
instance (i w : Nat) : Decidable (Bounds i w) := by unfold Bounds;infer_instance

theorem cover (i w : Nat) (h : Supported i w) : Bounds i w := by
  unfold Supported at h
  rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel
end ShadowNeighborTable
