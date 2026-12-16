import Phase13

namespace Phase21
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def weights : List AutoRank.Sector := ⟨2048,21,72311⟩ :: Phase13.weights
def rank := AutoRank.rank weights
def newRows : List Four.Row := [
  ⟨21,2048,2161,196608⟩,
  ⟨21,2048,276697,25165824⟩,
  ⟨21,2048,32829,2985984⟩,
  ⟨21,2048,12967,1179648⟩,
  ⟨21,2048,1617,147456⟩,
  ⟨21,2048,14559,1327104⟩,
  ⟨21,2048,807,73728⟩,
  ⟨21,2048,9693,884736⟩,
  ⟨21,2048,1813,165888⟩,
  ⟨21,2048,339,31104⟩,
  ⟨21,2048,265,24576⟩,
  ⟨21,2048,16149,1492992⟩,
  ⟨21,2048,153109,14155776⟩,
  ⟨21,2048,17011,1572864⟩
]
def rows : List Four.Row := newRows ++ Phase13.rows

theorem size : rows.length = 272 := by
  rw [rows,List.length_append,Phase13.size]
  rfl
theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel
theorem contraction {j i : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e
theorem wf : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i
theorem newEdge {r : Four.Row} (e : r ∈ newRows) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_left _ e,t,rfl,rfl⟩

end Phase21
