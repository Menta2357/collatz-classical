import CollatzResidualBase0Rank0P53Phase43

namespace P53Local49
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=49
def supports : List AutoRank.Sector := [
  ⟨6144,2097,21849⟩,
  ⟨165888,98353,1619⟩,
  ⟨18432,49,846179⟩,
  ⟨18432,12337,61373⟩,
  ⟨165888,6193,2158⟩,
  ⟨165888,24625,2158⟩,
  ⟨165888,43057,2158⟩,
  ⟨165888,61489,2158⟩,
  ⟨165888,79921,2158⟩,
  ⟨165888,116785,2158⟩,
  ⟨165888,135217,2158⟩,
  ⟨165888,153649,2158⟩]
def weights := P53Local43.weights ++ supports
def rank := AutoRank.rank weights
def extra : List Four.Row := [
  ⟨2097,6144,134257,393216⟩,
  ⟨2097,6144,1074061,3145728⟩,
  ⟨2097,6144,8156155,23887872⟩,
  ⟨2097,6144,75519,221184⟩,
  ⟨2097,6144,805543,2359296⟩,
  ⟨98353,165888,22380945,37748736⟩,
  ⟨98353,165888,28325883,47775744⟩,
  ⟨49,18432,277,98304⟩,
  ⟨49,18432,51,18432⟩,
  ⟨49,18432,4953,1769472⟩,
  ⟨49,18432,115,41472⟩,
  ⟨49,18432,4363,1572864⟩,
  ⟨49,18432,1081,393216⟩,
  ⟨49,18432,1617,589824⟩,
  ⟨49,18432,7454779,2717908992⟩,
  ⟨49,18432,1209,442368⟩,
  ⟨49,18432,265,98304⟩,
  ⟨49,18432,2125,786432⟩,
  ⟨49,18432,271879,100663296⟩,
  ⟨49,18432,3262579,1207959552⟩,
  ⟨49,18432,152925,56623104⟩,
  ⟨49,18432,203905,75497472⟩,
  ⟨12337,18432,526411,786432⟩,
  ⟨12337,18432,134761381,201326592⟩,
  ⟨12337,18432,4737703,7077888⟩,
  ⟨6193,165888,132133,3538944⟩,
  ⟨6193,165888,2378407,63700992⟩,
  ⟨24625,165888,525349,3538944⟩,
  ⟨24625,165888,9456295,63700992⟩,
  ⟨43057,165888,918565,3538944⟩,
  ⟨43057,165888,16534183,63700992⟩,
  ⟨61489,165888,1311781,3538944⟩,
  ⟨61489,165888,23612071,63700992⟩,
  ⟨79921,165888,1704997,3538944⟩,
  ⟨79921,165888,30689959,63700992⟩,
  ⟨116785,165888,2491429,3538944⟩,
  ⟨116785,165888,44845735,63700992⟩,
  ⟨135217,165888,2884645,3538944⟩,
  ⟨135217,165888,51923623,63700992⟩,
  ⟨153649,165888,3277861,3538944⟩,
  ⟨153649,165888,59001511,63700992⟩]
def rows := P53Local43.rows ++ extra

theorem counts : P53Local43.rows.length=391 ∧ supports.length=12 ∧ extra.length=41 ∧ rows.length=432 :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem retains {i j : Nat} (e : AutoRank.Edge P53Local43.rows j i) :
    AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  exact ⟨r,List.mem_append_left _ h,t,hj,hi⟩

theorem includes {i j : Nat} (e : AutoRank.Edge extra j i) :
    AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  exact ⟨r,List.mem_append_right _ h,t,hj,hi⟩

def dest (t : Nat) := 369768517786189873+369768517790072832*t
theorem p28 (t : Nat) : AutoRank.Edge rows (dest t) (9223372036757920685+9223372036854775808*t) :=
  retains ⟨⟨9223372036757920685,9223372036854775808,369768517786189873,369768517790072832⟩,List.mem_of_getElem? (i:=211) rfl,t,rfl,rfl⟩

theorem p28Support (t : Nat) : dest t % 165888 = 98353 := by
  unfold dest
  omega

theorem p28Price (t : Nat) : AutoRank.wt weights (dest t) = 1619 := by
  have lo : AutoRank.low weights 369768517786189873 369768517790072832 = 1619 := by decide +kernel
  have hi : AutoRank.high weights 369768517786189873 369768517790072832 = 1619 := by decide +kernel
  exact Nat.le_antisymm (Nat.le_trans (AutoRank.upper weights 369768517786189873 369768517790072832 t) (Nat.le_of_eq hi))
    (Nat.le_trans (Nat.le_of_eq lo.symm) (AutoRank.lower weights 369768517786189873 369768517790072832 t))

theorem critical : AutoRank.Edge rows 7454779 49 :=
  includes ⟨⟨49,18432,7454779,2717908992⟩,List.mem_of_getElem? (i:=14) rfl,0,rfl,rfl⟩

/-- A common phase-wide price for these two calls cannot keep the old P28 weight. -/
theorem incompatible (u : Nat)
    (incoming : 4096 * (u * (2 * 369768517786189873 + 1)) < 729 * (4962 * (2 * 9223372036757920685 + 1))) :
    u ≤ 22028 ∧ ¬4096 * (2 * 7454779 + 1) < 729 * (u * (2 * 49 + 1)) := by omega

theorem required (u : Nat) (outgoing : 4096 * (2 * 7454779 + 1) <
    729 * (u * (2 * 49 + 1))) : 846179 ≤ u := by omega

theorem paidPrice : AutoRank.wt weights 49 = 846179 := by decide +kernel

theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel
theorem contraction {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e
theorem strict {i j : Nat} (e : AutoRank.Edge rows j i) : rank j < rank i :=
  AutoRank.strict checked e
theorem wf432 : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle432 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i


def away (r : Four.Row) : Bool :=
  let m := Nat.gcd r.s 2048
  decide (r.b%m ≠ 49%m ∧ r.b%m ≠ 43%m ∧ r.b%m ≠ 217%m ∧ r.b%m ≠ 1557%m)
theorem awayNew : extra.all away = true := by decide +kernel

theorem noReentry {i j : Nat} (e : AutoRank.Edge extra j i) :
    ¬Target j ∧ ¬P53Local43.Target j ∧ ¬P53Local376.Target j := by
  obtain ⟨r,mem,t,rfl,rfl⟩ := e
  have ok := List.all_eq_true.mp awayNew r mem
  simp only [away,decide_eq_true_eq] at ok
  exact ⟨Four.affineAvoid ok.1,Four.affineAvoid ok.2.1,
    fun h => h.elim (Four.affineAvoid ok.2.2.1) (Four.affineAvoid ok.2.2.2)⟩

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

end P53Local49
