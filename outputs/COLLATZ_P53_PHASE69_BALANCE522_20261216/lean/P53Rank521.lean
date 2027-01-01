import CollatzResidualBase0Rank0P53Phase49

namespace P53Local521
set_option maxHeartbeats 180000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=55 ∨ i%2048=57 ∨ i%2048=69
def sectors : List AutoRank.Sector := [
  ⟨6144,55,8683⟩,
  ⟨55296,45111,1619⟩,
  ⟨55296,2103,736567⟩,
  ⟨55296,8247,736479⟩,
  ⟨55296,14391,736466⟩,
  ⟨55296,20535,736461⟩,
  ⟨55296,26679,736458⟩,
  ⟨55296,32823,736457⟩,
  ⟨55296,38967,736455⟩,
  ⟨55296,51255,736454⟩,
  ⟨2048,57,92616⟩,
  ⟨2048,69,5755⟩]
def weights := P53Local49.weights ++ sectors
def rank := AutoRank.rank weights

/-- Only the tenth call on the M32 row 451 is exchanged. -/
def obsolete : Four.Row := ⟨451,576,32381075511,41278242816⟩
def replacement : Four.Row := ⟨451,576,92210172063,117546246144⟩
def carried : List Four.Row := [
  ⟨451,576,38557,49152⟩,
  ⟨451,576,173509,221184⟩,
  ⟨451,576,1388077,1769472⟩,
  ⟨451,576,12492699,15925248⟩,
  ⟨451,576,1421391517,1811939328⟩,
  ⟨451,576,57566356465,73383542784⟩,
  ⟨451,576,921061703451,1174136684544⟩,
  ⟨451,576,129524302047,165112971264⟩,
  ⟨451,576,690796277587,880602513408⟩,
  ⟨451,576,172699069395,220150628352⟩,
  ⟨451,576,4797196371,6115295232⟩,
  ⟨451,576,4264174545,5435817984⟩,
  ⟨451,576,115132712733,146767085568⟩,
  ⟨451,576,51170094547,65229815808⟩,
  ⟨451,576,115665,147456⟩,
  ⟨451,576,3122973,3981312⟩,
  ⟨451,576,1387987,1769472⟩]
def added : List Four.Row := [
  ⟨451,576,92210172063,117546246144⟩,
  ⟨55,6144,21543,2359296⟩,
  ⟨55,6144,5383,589824⟩,
  ⟨55,6144,1789,196608⟩,
  ⟨55,6144,10725,1179648⟩,
  ⟨55,6144,7635,839808⟩,
  ⟨55,6144,12061,1327104⟩,
  ⟨55,6144,85767,9437184⟩,
  ⟨45111,55296,7699101,9437184⟩,
  ⟨45111,55296,721789,884736⟩,
  ⟨45111,55296,2887129,3538944⟩,
  ⟨45111,55296,12992083,15925248⟩,
  ⟨45111,55296,2887125,3538944⟩,
  ⟨45111,55296,11548501,14155776⟩,
  ⟨45111,55296,5132665,6291456⟩,
  ⟨45111,55296,2887123,3538944⟩,
  ⟨45111,55296,1443577,1769472⟩,
  ⟨2103,55296,538585,14155776⟩,
  ⟨2103,55296,2423635,63700992⟩,
  ⟨2103,55296,807877,21233664⟩,
  ⟨2103,55296,454429,11943936⟩,
  ⟨2103,55296,1211809,31850496⟩,
  ⟨2103,55296,275754301,7247757312⟩,
  ⟨8247,55296,2111449,14155776⟩,
  ⟨8247,55296,9501523,63700992⟩,
  ⟨8247,55296,3167173,21233664⟩,
  ⟨8247,55296,1781533,11943936⟩,
  ⟨8247,55296,4750753,31850496⟩,
  ⟨8247,55296,1081060669,7247757312⟩,
  ⟨14391,55296,3684313,14155776⟩,
  ⟨14391,55296,16579411,63700992⟩,
  ⟨14391,55296,5526469,21233664⟩,
  ⟨14391,55296,3108637,11943936⟩,
  ⟨14391,55296,8289697,31850496⟩,
  ⟨14391,55296,1886367037,7247757312⟩,
  ⟨20535,55296,5257177,14155776⟩,
  ⟨20535,55296,23657299,63700992⟩,
  ⟨20535,55296,7885765,21233664⟩,
  ⟨20535,55296,4435741,11943936⟩,
  ⟨20535,55296,11828641,31850496⟩,
  ⟨20535,55296,2691673405,7247757312⟩,
  ⟨26679,55296,6830041,14155776⟩,
  ⟨26679,55296,30735187,63700992⟩,
  ⟨26679,55296,10245061,21233664⟩,
  ⟨26679,55296,5762845,11943936⟩,
  ⟨26679,55296,15367585,31850496⟩,
  ⟨26679,55296,3496979773,7247757312⟩,
  ⟨32823,55296,8402905,14155776⟩,
  ⟨32823,55296,37813075,63700992⟩,
  ⟨32823,55296,12604357,21233664⟩,
  ⟨32823,55296,7089949,11943936⟩,
  ⟨32823,55296,18906529,31850496⟩,
  ⟨32823,55296,4302286141,7247757312⟩,
  ⟨38967,55296,9975769,14155776⟩,
  ⟨38967,55296,44890963,63700992⟩,
  ⟨38967,55296,14963653,21233664⟩,
  ⟨38967,55296,8417053,11943936⟩,
  ⟨38967,55296,22445473,31850496⟩,
  ⟨38967,55296,5107592509,7247757312⟩,
  ⟨51255,55296,13121497,14155776⟩,
  ⟨51255,55296,59046739,63700992⟩,
  ⟨51255,55296,19682245,21233664⟩,
  ⟨51255,55296,11071261,11943936⟩,
  ⟨51255,55296,29523361,31850496⟩,
  ⟨51255,55296,6718205245,7247757312⟩,
  ⟨57,6144,529,55296⟩,
  ⟨57,6144,30133,3145728⟩,
  ⟨57,6144,6355,663552⟩,
  ⟨57,6144,595,62208⟩,
  ⟨57,6144,87,9216⟩,
  ⟨57,6144,14809,1572864⟩,
  ⟨57,6144,66643,7077888⟩,
  ⟨57,6144,947809,100663296⟩,
  ⟨57,6144,3513,373248⟩,
  ⟨57,6144,14803,1572864⟩,
  ⟨4153,6144,37393,55296⟩,
  ⟨4153,6144,4254571,6291456⟩,
  ⟨4153,6144,448723,663552⟩,
  ⟨4153,6144,42067,62208⟩,
  ⟨4153,6144,6231,9216⟩,
  ⟨4153,6144,7009,10368⟩,
  ⟨4153,6144,265849,393216⟩,
  ⟨69,6144,139,12288⟩,
  ⟨69,6144,1117,98304⟩,
  ⟨69,6144,3349,294912⟩,
  ⟨4165,6144,4265905,6291456⟩,
  ⟨4165,6144,3599355,5308416⟩,
  ⟨4165,6144,28119,41472⟩,
  ⟨4165,6144,149971,221184⟩,
  ⟨4165,6144,199957,294912⟩]
def extra := carried ++ added
def kept := P53Local49.rows.take 134 ++ P53Local49.rows.drop 135
def rows := kept ++ added

theorem counts : P53Local49.rows.length=432 ∧ kept.length=431 ∧
    sectors.length=12 ∧ added.length=90 ∧ extra.length=107 ∧ rows.length=521 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem before : P53Local49.rows =
    P53Local49.rows.take 134 ++ (obsolete :: P53Local49.rows.drop 135) := by rfl
theorem after : kept = P53Local49.rows.take 125 ++
    (carried ++ P53Local49.rows.drop 143) := by rfl
theorem newCall : added.head? = some replacement := by rfl

theorem retains (r : Four.Row) (mem : r ∈ P53Local49.rows) (ok : r ≠ obsolete) :
    r ∈ rows := by
  rw [before,List.mem_append,List.mem_cons] at mem
  exact List.mem_append_left _ (List.mem_append.mpr (mem.imp_right (fun h => h.resolve_left ok)))

theorem includes {i j : Nat} (e : AutoRank.Edge extra j i) :
    AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  refine ⟨r,?_,t,hj,hi⟩
  rcases List.mem_append.mp h with old | new
  · apply List.mem_append_left
    rw [after]
    exact List.mem_append_right _ (List.mem_append_left _ old)
  · exact List.mem_append_right _ new

/-- Retaining the excluded call as well would invalidate this common rank. -/
theorem oldFails : AutoRank.check weights obsolete = false := by decide +kernel
theorem repaired : AutoRank.check weights replacement = true := by decide +kernel

/-- The entry from 341 really hits 69 only in this subprogression. -/
theorem entry69 (t : Nat) :
    (656133+1889568*t)%2048=69 ↔ t%64=26 := by omega
theorem cap69 (w : Nat) (h : 4096*(w*(2*(656133+1889568*26)+1)) <
    729*(557918780*(2*(8533+24576*26)+1))) : w ≤ 1291478 := by omega
theorem price69 (t : Nat) : AutoRank.wt weights (69+2048*t) = 5755 := by
  have lo : AutoRank.low weights 69 2048 = 5755 := by decide +kernel
  have hi : AutoRank.high weights 69 2048 = 5755 := by decide +kernel
  exact Nat.le_antisymm (Nat.le_trans (AutoRank.upper weights 69 2048 t) (Nat.le_of_eq hi))
    (Nat.le_trans (Nat.le_of_eq lo.symm) (AutoRank.lower weights 69 2048 t))

theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel
theorem contraction {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e
theorem strict {i j : Nat} (e : AutoRank.Edge rows j i) : rank j < rank i :=
  AutoRank.strict checked e
theorem wf521 : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle521 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i



def away (r : Four.Row) : Bool :=
  let m := Nat.gcd r.s 2048
  decide (r.b%m ≠ 55%m ∧ r.b%m ≠ 57%m ∧ r.b%m ≠ 69%m ∧ r.b%m ≠ 49%m ∧
    r.b%m ≠ 43%m ∧ r.b%m ≠ 217%m ∧ r.b%m ≠ 1557%m)
theorem awayNew : extra.all away = true := by decide +kernel

theorem noReentry {i j : Nat} (e : AutoRank.Edge extra j i) :
    ¬Target j ∧ ¬P53Local49.Target j ∧ ¬P53Local43.Target j ∧ ¬P53Local376.Target j := by
  obtain ⟨r,mem,t,rfl,rfl⟩ := e
  have ok := List.all_eq_true.mp awayNew r mem
  simp only [away,decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d,e1,f,g⟩ := ok
  exact ⟨fun h => h.elim (Four.affineAvoid a) (fun u =>
    u.elim (Four.affineAvoid b) (Four.affineAvoid c)), Four.affineAvoid d,
    Four.affineAvoid e1, fun h => h.elim (Four.affineAvoid f) (Four.affineAvoid g)⟩

theorem roots : rows.all (fun r => decide (1 < AutoRank.low weights r.a r.d)) = true :=
  by decide +kernel
theorem leaves : extra.all (fun r => decide (AutoRank.high weights r.b r.s = 1)) = true :=
  by decide +kernel

/-- Excludes even a single follow-up edge in this particular finite graph.
    A transfer on a leaf still needs an independent proof or the exterior. -/
theorem noFollow {i j k : Nat} (e : AutoRank.Edge extra j i) :
    ¬AutoRank.Edge rows k j := by
  intro next
  obtain ⟨r,mem,t,eq1,_⟩ := e
  obtain ⟨s,hs,u,_,eq2⟩ := next
  have top := of_decide_eq_true (List.all_eq_true.mp leaves r mem)
  have low := of_decide_eq_true (List.all_eq_true.mp roots s hs)
  have h1 := AutoRank.upper weights r.b r.s t
  have h2 := AutoRank.lower weights s.a s.d u
  rw [← eq1] at h1
  rw [← eq2] at h2
  exact (Nat.not_lt_of_ge (Nat.le_trans h2 (Nat.le_trans h1 (Nat.le_of_eq top)))) low

end P53Local521
