import P53Clean330

namespace P53Local29
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def weights : List AutoRank.Sector := [
  ⟨32,3,18343633636700⟩,
  ⟨256,199,51533280779097⟩,
  ⟨2048,341,51368694643925⟩,
  ⟨2048,1075,5844045072723609⟩,
  ⟨2048,7,1523560586720⟩,
  ⟨2048,13,15553⟩,
  ⟨2048,941,3⟩,
  ⟨2048,21,72311⟩,
  ⟨2048,25,558428⟩,
  ⟨2048,1,1285504245045⟩,
  ⟨2048,27,563126⟩,
  ⟨2048,31,279369⟩,
  ⟨2048,33,709996⟩,
  ⟨2048,37,49710⟩,
  ⟨2048,39,8730⟩,
  ⟨2048,677,69052⟩,
  ⟨2048,29,92072⟩]
def extra : List Four.Row := [
  ⟨2077,6144,265969,786432⟩,
  ⟨2077,6144,1196863,3538944⟩,
  ⟨2077,6144,19149819,56623104⟩,
  ⟨2077,6144,598431,1769472⟩,
  ⟨2077,6144,149605,442368⟩,
  ⟨2077,6144,852051,2519424⟩,
  ⟨2077,6144,224407,663552⟩,
  ⟨2077,6144,12766305,37748736⟩,
  ⟨2077,6144,34043479,100663296⟩,
  ⟨4125,6144,8251,12288⟩]
def rows := clean ++ extra
def rank := AutoRank.rank weights

theorem size340 : rows.length = 340 := by
  rw [rows,List.length_append,counts.2]
  rfl

/-- All 330 old rules are checked with the changed weights as well. -/
theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel

theorem contraction {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e

theorem strict {i j : Nat} (e : AutoRank.Edge rows j i) :
    rank j < rank i := AutoRank.strict checked e

theorem wf340 : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle340 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i

theorem oldEdge {i j : Nat} (e : AutoRank.Edge clean j i) : AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  exact ⟨r,List.mem_append_left _ h,t,hj,hi⟩

theorem paidIncoming (t : Nat) :
    4096 * rank (3727389+10871635968*t) < 729 * rank (1+6144*t) :=
  contraction (oldEdge (incoming1 t))

theorem edgeNew (r : Four.Row) (mem : r ∈ extra) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_right _ mem,t,rfl,rfl⟩

theorem critical : AutoRank.Edge rows 34043479 2077 :=
  edgeNew ⟨2077,6144,34043479,100663296⟩ (List.mem_of_getElem? (i:=8) rfl) 0

/-- On this specific chain the cap coming from frozen phase 1 is impossible.
    The destination has weight at least one, independent of all other weights. -/
theorem newMinimum (w : Nat)
    (h : 4096 * (2*34043479+1) < 729 * (w*(2*2077+1))) : 92072 ≤ w := by omega

theorem incompatibleFrozen (w : Nat)
    (h : 4096 * (w*(2*3727389+1)) < 729 * rank330 1)
    (g : 4096 * (2*34043479+1) < 729 * (w*(2*2077+1))) : False := by
  have := frozenLimit w h
  have := newMinimum w g
  omega

end P53Local29
