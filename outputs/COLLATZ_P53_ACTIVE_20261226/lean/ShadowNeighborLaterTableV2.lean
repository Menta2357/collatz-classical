import ShadowLowBridge
import ShadowLowStep
namespace ShadowNeighborLaterTableV2
open ShadowLowBridge
open Shadow17Books (A c)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def row (i w r : Nat) : Row := match i,w,r with
  | 0,1,0 => ⟨0,1,139,5,2,7,8,9,8,59⟩
  | 1,2,0 => ⟨1,2,197,5,1,5,9,359,170,59⟩
  | 3,4,0 => ⟨3,4,383,7,2,7,11,1373,1466,1827⟩
  | 4,3,0 => ⟨4,3,313,6,2,7,10,353,251,361⟩
  | 0,1,1 => ⟨0,1,413,5,1,7,9,303,143,59⟩
  | 1,2,1 => ⟨1,2,583,6,1,5,10,543,386,361⟩
  | 3,4,1 => ⟨3,4,1117,7,1,5,12,2999,1601,3875⟩
  | 4,3,1 => ⟨4,3,923,7,2,7,11,817,872,1827⟩
  | 2,4,0 => ⟨2,4,221,5,2,5,7,111,209,59⟩
  | 2,4,1 => ⟨2,4,631,6,2,5,8,207,587,105⟩
  | 5,4,0 => ⟨5,4,437,4,0,7,7,37,20,49⟩
  | 5,4,1 => ⟨5,4,1279,5,0,7,8,197,182,59⟩
  | _,_,_ => ⟨0,0,0,0,0,0,0,0,0,0⟩
def minH (i : Nat) : Nat := if i=2∨i=5 then 2 else 6
def Supported (i w r : Nat) : Prop :=
  ((i=0∧w=1)∨(i=1∧w=2)∨(i=3∧w=4)∨(i=4∧w=3)∨(i=2∧w=4)∨(i=5∧w=4)) ∧ (r=0∨r=1)
def Bounds (i w r : Nat) : Prop :=
  let R := row i w r
  Valid R ∧ R.C+3^(r+2)*2^w=3^(r+2)*c i+2^(w+r+1) ∧
  R.W=w+r+1+minH i ∧ 4≤R.p ∧ R.p≤7 ∧ R.d≤2 ∧ (R.B=5∨R.B=7) ∧
  3*(i+r+2)+2*R.d+3≤3*R.p+2*A i
instance (i w r : Nat) : Decidable (Bounds i w r) := by unfold Bounds; infer_instance

theorem cover (i w r : Nat) (h : Supported i w r) : Bounds i w r := by
  obtain ⟨P,Q⟩ := h
  rcases P with p|p|p|p|p|p <;> obtain ⟨rfl,rfl⟩ := p <;> rcases Q with rfl|rfl <;> decide +kernel
end ShadowNeighborLaterTableV2
