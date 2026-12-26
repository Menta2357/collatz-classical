import TailH200OrbitBudget
import TailH200JointPrice
namespace TailH200RootFreeFrontier
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
set_option maxHeartbeats 1500000
-- A replacement preserves the exterior rank margin, not descent relative to the replaced witness.
def Leaf (j : Nat) : Prop := ∃ w p, p ∈ leaves ∧ j = p.at w
def Frontier (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ j%36864≠12526 ∧
    (TailSmallOrbitFrontier.Wall j ∨ Leaf j) ∧ ¬16384 ∣ j+2

private theorem residue (p : Prog) (v : Nat) (hp : p ∈ leaves) :
    p.at v %4096 ≠ 238 ∧ ¬16384 ∣ p.at v+2 := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [Prog.at,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9] <;> omega

theorem replace (B outer : Nat) (h : TailSmallOrbitFrontier.Boundary (B*24576) outer) :
    Frontier B outer := by
  obtain ⟨j,s,b,wall,nd⟩ := h
  by_cases hit : j%36864=12526
  · have eq : j=root.at (j/36864) := by
      dsimp only [root,Prog.at]
      omega
    rw [eq] at s b
    obtain ⟨p,hp,sp,bp⟩ := TailH200JointPrice.failure B outer (j/36864) s b
    obtain ⟨r,n⟩ := residue p (j/36864) hp
    refine ⟨p.at (j/36864),sp,bp,?_,Or.inr ⟨j/36864,p,hp,rfl⟩,n⟩
    omega
  · have s' : Slack B outer j := by
      unfold Slack at *
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (by omega)) s
    exact ⟨j,s',b,hit,Or.inl wall,nd⟩

theorem h200 (v : Nat) (get : Get (Q19Second.org (TailH200OrbitBudget.t v)))
    (bad : ¬Transfer (Q19Second.org (TailH200OrbitBudget.t v))) :
    Frontier (2^185) (Q19Second.org (TailH200OrbitBudget.t v)) := by
  obtain ⟨j,s,b,w,n⟩ := TailH200OrbitBudget.boundary v get bad
  apply replace
  refine ⟨j,?_,b,w,n⟩
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (by decide)) s

#print axioms replace
#print axioms h200
end TailH200RootFreeFrontier
