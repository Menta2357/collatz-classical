import P53Rank322

namespace P53Local345
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def weights : List AutoRank.Sector := [
  ⟨32,3,17179869184⟩,
  ⟨256,199,68719476736⟩,
  ⟨2048,341,557918780⟩,
  ⟨2048,1075,63472558907⟩,
  ⟨2048,7,16547492⟩,
  ⟨2048,13,15553⟩,
  ⟨2048,941,3⟩,
  ⟨2048,21,72311⟩,
  ⟨2048,25,558428⟩,
  ⟨2048,1,13961946⟩,
  ⟨2048,27,563126⟩,
  ⟨2048,31,279369⟩,
  ⟨2048,33,709996⟩,
  ⟨2048,37,49710⟩]
def rank := AutoRank.rank weights

def extra : List Four.Row := [
  ⟨33,2048,625,36864⟩,
  ⟨33,2048,213589,12582912⟩,
  ⟨33,2048,351,20736⟩,
  ⟨33,2048,1875,110592⟩,
  ⟨33,2048,22501,1327104⟩,
  ⟨33,2048,2811,165888⟩,
  ⟨33,2048,3745,221184⟩,
  ⟨33,2048,415,24576⟩,
  ⟨33,2048,4953,294912⟩,
  ⟨33,2048,115,6912⟩,
  ⟨33,2048,2449,147456⟩,
  ⟨33,2048,4233189,254803968⟩,
  ⟨33,2048,418087,25165824⟩,
  ⟨33,2048,811,49152⟩,
  ⟨33,2048,2739,165888⟩,
  ⟨33,2048,19477,1179648⟩,
  ⟨37,6144,19417,3145728⟩,
  ⟨37,6144,331771,53747712⟩,
  ⟨37,6144,1819,294912⟩,
  ⟨37,6144,12283,1990656⟩,
  ⟨37,6144,907,147456⟩,
  ⟨37,6144,7261,1179648⟩,
  ⟨37,6144,2721,442368⟩]
def rows : List Four.Row := P53Local322.rows ++ extra

theorem size : rows.length = 345 := by
  rw [rows,List.length_append,P53Local322.size]
  decide +kernel

/-- All 322 old calls are checked again with the *new* weights. -/
theorem priorChecked : P53Local322.rows.all (AutoRank.check weights) = true := by
  decide +kernel

theorem newChecked : extra.all (AutoRank.check weights) = true := by
  decide +kernel

theorem checked : rows.all (AutoRank.check weights) = true := by
  simp only [rows,List.all_append,priorChecked,newChecked,Bool.true_and]

theorem contraction {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096*rank j < 729*rank i := AutoRank.contraction checked e

theorem strict {i j : Nat} (e : AutoRank.Edge rows j i) :
    rank j < rank i := AutoRank.strict checked e

theorem wf : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked

theorem noCycle (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i

theorem edgeNew (r : Four.Row) (mem : r ∈ extra) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_right _ mem,t,rfl,rfl⟩

end P53Local345
