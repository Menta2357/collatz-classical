import TailH200RootFreeFrontier
import TailEvenClean36Uniform
namespace TailH200CleanFrontier
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
def OpenLeaf (j : Nat) : Prop := ∃ w,
  j=p0.at w ∨ j=p5.at w ∨ j=p6.at w ∨ j=p8.at w ∨ j=p9.at w ∨
    (j=p3.at w ∧ w%9≠0 ∧ w%9≠2 ∧ w%9≠8)
def Frontier (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ j%36864≠12526 ∧ ¬16384 ∣ j+2 ∧
        (TailSmallOrbitFrontier.Wall j ∨ Clean j ∨ OpenLeaf j)
private theorem smaller (B C outer j : Nat) (hc : B≤C) (s : Slack C outer j) :
    Slack B outer j := by
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (Nat.mul_le_mul_left 4096 hc)) s
private theorem cleanResult (B outer j : Nat) (cl : Clean j) (s : Slack B outer j)
    (b : ¬Transfer j) : Frontier B outer := by
  have odd := cl.1
  exact ⟨j,s,b,by omega,by omega,Or.inr (Or.inl cl)⟩
private theorem boundedResult (C outer j : Nat) (hc : C≤2^86) (s : Slack (2^185) outer j)
    (r : BoundedClean C j) (b : ¬Transfer j) : Frontier (2^63) outer := by
  have hcap : 2^63*(2^36*C)≤2^185 := by omega
  obtain ⟨i,c,sl,bi⟩ := TailEvenCleanDirect.failure (2^63) C outer j (smaller _ _ _ _ hcap s) r b
  exact cleanResult _ _ _ c sl bi
private theorem p4Rule (v : Nat) : BoundedClean 6943 (p4.at v) := by
  have eq : p4.at v = 88+96*(p4.at v/96) := by dsimp only [p4,Prog.at]; omega
  rw [eq]
  exact TailEvenCleanDirect.transfer88_96 _
private theorem p3Rule0 (v : Nat) (h : v%9=0) :
    BoundedClean (2^86) (p3.at v) := by
  have eq : p3.at v = 36+864*(p3.at v/864) := by dsimp only [p3,Prog.at]; omega
  rw [eq]
  exact TailEvenClean36Uniform.bounded _
private theorem p3Rule2 (v : Nat) (h : v%9=2) :
    BoundedClean 5245777728 (p3.at v) := by
  have eq : p3.at v = 708+1728*(p3.at v/1728) := by dsimp only [p3,Prog.at]; omega
  rw [eq]
  exact TailEvenCleanMore.transfer708_1728 _
private theorem p3Rule8 (v : Nat) (h : v%9=8) :
    BoundedClean 1374094196 (p3.at v) := by
  have eq : p3.at v = 132+1728*(p3.at v/1728) := by dsimp only [p3,Prog.at]; omega
  rw [eq]
  exact TailEvenCleanMore.transfer132_1728 _
theorem reduce (outer : Nat) (h : TailH200RootFreeFrontier.Frontier (2^185) outer) :
    Frontier (2^63) outer := by
  obtain ⟨j,s,b,nr,w,nd⟩ := h
  have small : Slack (2^63) outer j := smaller _ _ _ _ (by decide) s
  rcases w with wall | ⟨v,p,hp,eq⟩
  · exact ⟨j,small,b,nr,nd,Or.inl wall⟩
  · subst j
    simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,small,b,nr,nd,Or.inr (Or.inr ⟨v,Or.inl rfl⟩)⟩
    · exact cleanResult _ _ _ (by unfold Clean; dsimp only [p1,Prog.at]; omega) small b
    · exact cleanResult _ _ _ (by unfold Clean; dsimp only [p2,Prog.at]; omega) small b
    · by_cases h0 : v%9=0
      · exact boundedResult _ _ _ (by decide) s (p3Rule0 v h0) b
      by_cases h2 : v%9=2
      · exact boundedResult _ _ _ (by decide) s (p3Rule2 v h2) b
      by_cases h8 : v%9=8
      · exact boundedResult _ _ _ (by decide) s (p3Rule8 v h8) b
      exact ⟨_,small,b,nr,nd,Or.inr (Or.inr ⟨v,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,h0,h2,h8⟩))))⟩)⟩
    · exact boundedResult _ _ _ (by decide) s (p4Rule v) b
    · exact ⟨_,small,b,nr,nd,Or.inr (Or.inr ⟨v,Or.inr (Or.inl rfl)⟩)⟩
    · exact ⟨_,small,b,nr,nd,Or.inr (Or.inr ⟨v,Or.inr (Or.inr (Or.inl rfl))⟩)⟩
    · exact cleanResult _ _ _ (by unfold Clean; dsimp only [p7,Prog.at]; omega) small b
    · exact ⟨_,small,b,nr,nd,Or.inr (Or.inr ⟨v,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)⟩
    · exact ⟨_,small,b,nr,nd,Or.inr (Or.inr ⟨v,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)⟩
theorem h200 (v : Nat) (get : Get (Q19Second.org (TailH200OrbitBudget.t v)))
    (bad : ¬Transfer (Q19Second.org (TailH200OrbitBudget.t v))) :
    Frontier (2^63) (Q19Second.org (TailH200OrbitBudget.t v)) :=
  reduce _ (TailH200RootFreeFrontier.h200 v get bad)
#print axioms reduce
#print axioms h200
end TailH200CleanFrontier
