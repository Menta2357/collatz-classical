import Phase13

namespace P53Rank289
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

/-- The changed 341 weight dominates the sealed old 341 sector by max semantics. -/
def weights : List AutoRank.Sector :=
  ⟨2048,25,558428⟩ :: ⟨2048,21,72311⟩ :: ⟨2048,341,75305992⟩ :: Phase13.weights

def rank := AutoRank.rank weights

def rows21 : List Four.Row := [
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
  ⟨21,2048,17011,1572864⟩]
def rows25 : List Four.Row := [
  ⟨25,2048,985,73728⟩,
  ⟨25,2048,4435,331776⟩,
  ⟨25,2048,10507,786432⟩,
  ⟨25,2048,166873,12582912⟩,
  ⟨25,2048,2534395,191102976⟩,
  ⟨25,2048,26397,1990656⟩,
  ⟨25,2048,11731,884736⟩,
  ⟨25,2048,157,12288⟩,
  ⟨25,2048,265,20736⟩,
  ⟨25,2048,20155,1572864⟩,
  ⟨25,2048,5035,393216⟩,
  ⟨25,2048,322225,25165824⟩,
  ⟨25,2048,50973,3981312⟩,
  ⟨25,2048,60411,4718592⟩,
  ⟨25,2048,1857,147456⟩,
  ⟨25,2048,9907,786432⟩,
  ⟨25,2048,4179,331776⟩]
def rows : List Four.Row := Phase13.rows ++ rows21 ++ rows25

theorem size21 : rows21.length = 14 := by decide +kernel
theorem size25 : rows25.length = 17 := by decide +kernel
theorem size : rows.length = 289 := by
  simp only [rows,List.length_append,Phase13.size,size21,size25]

theorem checkedOld : Phase13.rows.all (AutoRank.check weights) = true := by decide +kernel
theorem checked21 : rows21.all (AutoRank.check weights) = true := by decide +kernel
theorem checked25 : rows25.all (AutoRank.check weights) = true := by decide +kernel
theorem checked : rows.all (AutoRank.check weights) = true := by
  simp only [rows,List.all_append,checkedOld,checked21,checked25,Bool.true_and]

theorem contraction {j i : Nat} (e : AutoRank.Edge rows j i) :
    4096*rank j < 729*rank i := AutoRank.contraction checked e
theorem wf : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i

theorem edge21 (r : Four.Row) (mem : r ∈ rows21) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_left _ (List.mem_append_right _ mem),t,rfl,rfl⟩
theorem edge25 (r : Four.Row) (mem : r ∈ rows25) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_right _ mem,t,rfl,rfl⟩
theorem contraction21 (r : Four.Row) (mem : r ∈ rows21) (t : Nat) :
    4096*rank (r.b+r.s*t) < 729*rank (r.a+r.d*t) :=
  contraction (edge21 r mem t)

def oldWeights : List AutoRank.Sector :=
  ⟨2048,25,558428⟩ :: ⟨2048,21,72311⟩ :: Phase13.weights

theorem criticalRow :
    (⟨20821,24576,499737,589824⟩ : Four.Row) ∈ Phase13.rows := by
  exact List.mem_of_getElem? (i:=96) rfl
theorem oldWeightFails :
    AutoRank.check oldWeights ⟨20821,24576,499737,589824⟩ = false := by decide +kernel
theorem lower341 :
    729*(3672168*(2*20821+1)) ≤ 4096*(558428*(2*499737+1)) := by decide +kernel

end P53Rank289
