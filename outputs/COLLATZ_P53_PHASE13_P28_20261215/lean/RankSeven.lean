import AutoRank
import Seven

namespace RankSeven
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def weights : List AutoRank.Sector := [
  ⟨32,3,17179869184⟩,
  ⟨256,199,68719476736⟩,
  ⟨2048,341,3672168⟩,
  ⟨2048,1075,417770275⟩,
  ⟨2048,7,108914⟩]
def newRows : List Four.Row := [
  ⟨7,2048,1137,294912⟩,
  ⟨7,2048,109221,28311552⟩,
  ⟨7,2048,46075,11943936⟩,
  ⟨7,2048,319,82944⟩,
  ⟨7,2048,145381,37748736⟩,
  ⟨7,2048,2269,589824⟩]
def rows := (Four.rows ++ Seven.extra) ++ newRows
def rank := AutoRank.rank weights
def Edge := AutoRank.Edge rows

theorem count : rows.length = 217 := by decide +kernel
theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel

theorem contraction {j i : Nat} (h : Edge j i) :
    4096*rank j < 729*rank i := AutoRank.contraction checked h

theorem strict {j i : Nat} (h : Edge j i) : rank j < rank i :=
  AutoRank.strict checked h

theorem wellFounded : WellFounded Edge := AutoRank.wellFounded checked
theorem noCycle (i : Nat) : ¬ Relation.TransGen Edge i i := AutoRank.noCycle checked i

theorem includesFour {j i : Nat} (h : Four.Edge j i) : Edge j i := by
  obtain ⟨e,he,t,hj,hi⟩ := h
  exact ⟨e,List.mem_append_left _ (List.mem_append_left _ he),t,hj,hi⟩

theorem includesSeven {j i : Nat} (h : Seven.New j i) : Edge j i := by
  obtain ⟨e,he,t,hj,hi⟩ := h
  exact ⟨e,List.mem_append_left _ (List.mem_append_right _ he),t,hj,hi⟩

theorem newEdge {e : Four.Row} (mem : e ∈ newRows) (t : Nat) :
    Edge (e.b+e.s*t) (e.a+e.d*t) :=
  ⟨e,List.mem_append_right _ mem,t,rfl,rfl⟩

end RankSeven
