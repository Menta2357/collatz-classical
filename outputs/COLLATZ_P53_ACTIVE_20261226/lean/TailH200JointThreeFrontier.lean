import TailH200JointThree
import TailH200KraftFrontier
namespace TailH200JointThreeFrontier
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
open TailH200JointThree (retained)
set_option maxHeartbeats 1500000
private theorem smaller (B C outer j : Nat) (hc : B≤C) (s : Slack C outer j) :
    Slack B outer j := by
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (Nat.mul_le_mul_left 4096 hc)) s
theorem price (p : Prog) (v : Nat) (hp : p ∈ retained) :
    newRank (p.at v) ≤ 5462*newRank (root.at v) := by
  simp only [retained,List.mem_cons,List.not_mem_nil,or_false] at hp
  have one : AutoRank.high weights522 p.a p.d=1 := by
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  have h := AutoRank.upper weights522 p.a p.d v
  rw [one] at h
  have wj : newRank (p.at v)≤2*p.at v+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*p.at v+1) h
  have wo : 2*root.at v+1≤newRank (root.at v) := by
    have H := Nat.mul_le_mul_right (2*root.at v+1)
      (AutoRank.baseBound (fun g => decide (root.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have size : 2*p.at v+1≤5462*(2*root.at v+1) := by
    rcases hp with rfl|rfl|rfl <;> dsimp only [root,p0,p3,p9,Prog.at] <;> omega
  exact Nat.le_trans wj (Nat.le_trans size (Nat.mul_le_mul_left 5462 wo))
theorem failure (B outer v : Nat) (hb : 0<B) (s : Slack (B*5462) outer (root.at v))
    (get : Get outer) (bad : ¬Transfer (root.at v)) :
    ∃ p, p ∈ retained ∧ Slack B outer (p.at v) ∧ ¬Transfer (p.at v) := by
  apply Classical.byContradiction
  intro h
  apply bad
  apply TailH200JointThree.jointThree v outer (smaller _ _ _ _ (by omega) s) get
  intro p hp
  apply Classical.byContradiction
  intro bp
  apply h
  refine ⟨p,hp,?_,bp⟩
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (price p v hp)) s
def Leaf (j : Nat) : Prop := ∃ v p, p ∈ retained ∧ j=p.at v
def Frontier (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ j%36864≠12526 ∧
    (TailSmallOrbitFrontier.Wall j ∨ Leaf j) ∧ ¬16384 ∣ j+2
private theorem residue (v : Nat) (p : Prog) (hp : p ∈ retained) :
    p.at v%36864≠12526 ∧ ¬16384 ∣ p.at v+2 := by
  simp only [retained,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> dsimp only [p0,p3,p9,Prog.at] <;> omega
theorem replace (B outer : Nat) (hb : 0<B) (get : Get outer)
    (h : TailSmallOrbitFrontier.Boundary (B*5462) outer) : Frontier B outer := by
  obtain ⟨j,s,b,wall,nd⟩ := h
  by_cases hit : j%36864=12526
  · have eq : j=root.at (j/36864) := by dsimp only [root,Prog.at];omega
    rw [eq] at s b
    obtain ⟨p,hp,sp,bp⟩ := failure B outer (j/36864) hb s get b
    obtain ⟨r,n⟩ := residue (j/36864) p hp
    exact ⟨p.at (j/36864),sp,bp,r,Or.inr ⟨j/36864,p,hp,rfl⟩,n⟩
  · exact ⟨j,smaller _ _ _ _ (by omega) s,b,hit,Or.inl wall,nd⟩
theorem h200 (v : Nat) (get : Get (Q19Second.org (TailH200OrbitBudget.t v)))
    (bad : ¬Transfer (Q19Second.org (TailH200OrbitBudget.t v))) :
    Frontier (2^187) (Q19Second.org (TailH200OrbitBudget.t v)) := by
  obtain ⟨j,s,b,w,n⟩ := TailH200OrbitBudget.boundary v get bad
  apply replace _ _ (by decide) get
  exact ⟨j,smaller _ _ _ _ (by decide) s,b,w,n⟩
theorem h200Kraft (w : Nat) (get : Get (Q19Second.org (TailH200OrbitBudget.t (TailH200KraftPort.v w))))
    (bad : ¬Transfer (Q19Second.org (TailH200OrbitBudget.t (TailH200KraftPort.v w)))) :
    Frontier (2^200) (Q19Second.org (TailH200OrbitBudget.t (TailH200KraftPort.v w))) := by
  obtain ⟨j,s,b⟩ := TailH200KraftPort.lowerBad w get bad
  have bd := TailSmallOrbitFrontier.finiteBoundary _ _ (TailSmallOrbitPrior.fromSlack _ _ j (by decide) get s b)
  obtain ⟨i,si,bi,wi,ni⟩ := bd
  apply replace _ _ (by decide) get
  exact ⟨i,smaller _ _ _ _ (by decide) si,bi,wi,ni⟩
end TailH200JointThreeFrontier
