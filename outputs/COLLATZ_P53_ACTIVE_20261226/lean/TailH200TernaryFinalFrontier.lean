import TailH200TernaryZeroOne
namespace TailH200TernaryFinalFrontier
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
open TailH200JointTernary (root0 root1 root2 z p91 p92 case1)
open TailH200TernaryZeroOne (last)
set_option maxHeartbeats 1500000
def newRows : List (Prog × Prog) := [(root0,last),(root1,z),(root1,p91),(root2,p92)]
theorem price (r p : Prog) (w : Nat) (hp : (r,p) ∈ newRows) :
    newRank (p.at w)≤384*newRank (r.at w) := by
  simp only [newRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Nat.le_trans (TailH200TernaryZeroOne.lastPrice w) (Nat.mul_le_mul_right _ (by decide : 33≤384))
  · exact TailH200JointTernary.price _ _ _ (by decide +kernel)
  · exact TailH200JointTernary.price _ _ _ (by decide +kernel)
  · exact TailH200JointTernary.price _ _ _ (by decide +kernel)
private theorem smaller (B C outer j : Nat) (hc : B≤C) (s : Slack C outer j) :
    Slack B outer j := by
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (Nat.mul_le_mul_left 4096 hc)) s
theorem failure (B outer v : Nat) (hb : 97≤B)
    (s : Slack (B*384) outer (root.at v)) (get : Get outer) (bad : ¬Transfer (root.at v)) :
    ∃ r p w, (r,p) ∈ newRows ∧ root.at v=r.at w ∧ Slack B outer (p.at w) ∧ ¬Transfer (p.at w) := by
  apply Classical.byContradiction
  intro none
  apply bad
  let w := v/3
  have pay (r p : Prog) (hp : (r,p) ∈ newRows) (eq : root.at v=r.at w) : Transfer (p.at w) := by
    apply Classical.byContradiction
    intro bp
    apply none
    refine ⟨r,p,w,hp,eq,?_,bp⟩
    rw [eq] at s
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (price r p w hp)) s
  by_cases h0 : v%3=0
  · have eq : root.at v=root0.at w := by dsimp [root,root0,Prog.at,w];omega
    rw [eq]
    have sl : Slack 36865 outer (root0.at w) := by rw [←eq];exact smaller _ _ _ _ (by omega) s
    exact TailH200TernaryZeroOne.zeroOne w outer sl get (pay root0 last (by decide +kernel) eq)
  by_cases h1 : v%3=1
  · have eq : root.at v=root1.at w := by dsimp [root,root1,Prog.at,w];omega
    rw [eq]
    have sl : Slack 3 outer (root1.at w) := by rw [←eq];exact smaller _ _ _ _ (by omega) s
    exact case1 w outer sl get (pay root1 z (by decide +kernel) eq) (pay root1 p91 (by decide +kernel) eq)
  · have eq : root.at v=root2.at w := by dsimp [root,root2,TailH200JointOneResidue2.root2,Prog.at,w];omega
    rw [eq]
    have sl : Slack 15 outer (root2.at w) := by rw [←eq];exact smaller _ _ _ _ (by omega) s
    exact TailH200JointOneResidue2.jointOne w outer sl get (pay root2 p92 (by decide +kernel) eq)

-- The four explicit leaves remain inside Wall. No narrowing by counting labels.
theorem wallResidue (w : Nat) (r p : Prog) (hp : (r,p) ∈ newRows) :
    TailSmallOrbitFrontier.Wall (p.at w) ∧ p.at w%36864≠12526 ∧ ¬16384 ∣ p.at w+2 := by
  simp only [newRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals unfold TailSmallOrbitFrontier.Wall
  all_goals dsimp [last,TailH200TernaryZeroOne.last,z,p91,p92,TailH200JointOneResidue2.p92,Prog.at] <;> omega
def Frontier (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ TailSmallOrbitFrontier.Wall j ∧
       j%36864≠12526 ∧ ¬16384 ∣ j+2
theorem replace (B outer : Nat) (hb : 97≤B) (get : Get outer)
    (h : TailSmallOrbitFrontier.Boundary (B*384) outer) : Frontier B outer := by
  obtain ⟨j,s,b,wall,nd⟩ := h
  by_cases hit : j%36864=12526
  · have eq : j=root.at (j/36864) := by dsimp only [root,Prog.at];omega
    rw [eq] at s b
    obtain ⟨r,p,w,hp,_,sp,bp⟩ := failure B outer (j/36864) hb s get b
    obtain ⟨wp,nr,n⟩ := wallResidue w r p hp
    exact ⟨p.at w,sp,bp,wp,nr,n⟩
  · exact ⟨j,smaller _ _ _ _ (by omega) s,b,wall,hit,nd⟩
theorem h200 (v : Nat) (get : Get (Q19Second.org (TailH200OrbitBudget.t v)))
    (bad : ¬Transfer (Q19Second.org (TailH200OrbitBudget.t v))) :
    Frontier (2^191) (Q19Second.org (TailH200OrbitBudget.t v)) := by
  obtain ⟨j,s,b,w,n⟩ := TailH200OrbitBudget.boundary v get bad
  apply replace _ _ (by decide) get
  exact ⟨j,smaller _ _ _ _ (by decide) s,b,w,n⟩
theorem h200Kraft (w : Nat) (get : Get (Q19Second.org (TailH200OrbitBudget.t (TailH200KraftPort.v w))))
    (bad : ¬Transfer (Q19Second.org (TailH200OrbitBudget.t (TailH200KraftPort.v w)))) :
    Frontier (2^204) (Q19Second.org (TailH200OrbitBudget.t (TailH200KraftPort.v w))) := by
  obtain ⟨j,s,b⟩ := TailH200KraftPort.lowerBad w get bad
  have bd := TailSmallOrbitFrontier.finiteBoundary _ _ (TailSmallOrbitPrior.fromSlack _ _ j (by decide) get s b)
  obtain ⟨i,si,bi,wi,ni⟩ := bd
  apply replace _ _ (by decide) get
  exact ⟨i,smaller _ _ _ _ (by decide) si,bi,wi,ni⟩
end TailH200TernaryFinalFrontier
