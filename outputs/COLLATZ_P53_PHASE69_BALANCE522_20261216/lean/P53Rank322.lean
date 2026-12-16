import P53Rank289

namespace P53Local322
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
  ⟨2048,31,279369⟩]
def rank := AutoRank.rank weights

def extra : List Four.Row := [
  ⟨1,6144,37,98304⟩,
  ⟨1,6144,339,884736⟩,
  ⟨1,6144,73,196608⟩,
  ⟨1,6144,14203,37748736⟩,
  ⟨1,6144,93,248832⟩,
  ⟨1,6144,61,165888⟩,
  ⟨1,6144,139,393216⟩,
  ⟨1,6144,4953,14155776⟩,
  ⟨1,6144,1081,3145728⟩,
  ⟨1,6144,1617,4718592⟩,
  ⟨1,6144,3727389,10871635968⟩,
  ⟨1,6144,601,1769472⟩,
  ⟨1,6144,38497,113246208⟩,
  ⟨1,6144,1597,4718592⟩,
  ⟨1,6144,43,147456⟩,
  ⟨1,6144,349,1179648⟩,
  ⟨1,6144,85,294912⟩,
  ⟨2049,6144,131185,393216⟩,
  ⟨2049,6144,1049485,3145728⟩,
  ⟨2049,6144,33583525,100663296⟩,
  ⟨2049,6144,3542011,10616832⟩,
  ⟨27,2048,1345,98304⟩,
  ⟨27,2048,2756167,201326592⟩,
  ⟨27,2048,3027,221184⟩,
  ⟨27,2048,4033,294912⟩,
  ⟨27,2048,6045,442368⟩,
  ⟨27,2048,687865,50331648⟩,
  ⟨27,2048,435289,31850496⟩,
  ⟨27,2048,2751451,201326592⟩,
  ⟨31,4096,9177,1179648⟩,
  ⟨31,4096,69693,8957952⟩,
  ⟨31,4096,1566229,201326592⟩,
  ⟨31,4096,763,98304⟩]
def rows : List Four.Row := P53Rank289.rows ++ extra

theorem size : rows.length = 322 := by
  rw [rows,List.length_append,P53Rank289.size]
  decide +kernel

/-- All 289 old calls are checked again with the *new* weights. -/
theorem priorChecked : P53Rank289.rows.all (AutoRank.check weights) = true := by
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

end P53Local322
