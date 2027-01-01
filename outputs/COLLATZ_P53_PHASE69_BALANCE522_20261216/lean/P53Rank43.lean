import CollatzResidualBase0Rank0P53Phase217_1557

namespace P53Local43
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=43
def adjust (v : AutoRank.Sector) : AutoRank.Sector :=
  if v.m=2048 ∧ v.r=941 then ⟨2048,941,4962⟩ else v
def weights := (P53Local376.weights.map adjust) ++ [⟨2048,43,22025⟩]
def rank := AutoRank.rank weights
def extra : List Four.Row := [
  ⟨43,6144,1393,196608⟩,
  ⟨43,6144,12543,1769472⟩,
  ⟨43,6144,150523,21233664⟩,
  ⟨43,6144,44587,6291456⟩,
  ⟨43,6144,150483,21233664⟩,
  ⟨43,6144,4179,589824⟩,
  ⟨43,6144,789,110592⟩,
  ⟨43,6144,4737,663552⟩,
  ⟨43,6144,101049,14155776⟩,
  ⟨43,6144,170517,23887872⟩,
  ⟨43,6144,134727,18874368⟩,
  ⟨2091,6144,535513,1572864⟩,
  ⟨2091,6144,602451,1769472⟩,
  ⟨2091,6144,66937,196608⟩,
  ⟨2091,6144,4284019,12582912⟩]
def rows := P53Local376.rows ++ extra

theorem counts : P53Local376.rows.length=376 ∧ extra.length=15 ∧ rows.length=391 :=
  ⟨rfl,rfl,rfl⟩
theorem retains {i j : Nat} (e : AutoRank.Edge P53Local376.rows j i) :
    AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  exact ⟨r,List.mem_append_left _ h,t,hj,hi⟩

theorem includes {i j : Nat} (e : AutoRank.Edge extra j i) :
    AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  exact ⟨r,List.mem_append_right _ h,t,hj,hi⟩

/-- Preserve both older calls to 43, including the P28 source. -/
theorem p28 (t : Nat) : AutoRank.Edge rows (5040368888782875344934003960956932374571+5040368888782875344934003960956936257536*t) (125725136747920421460999702454947064454061+125725136747920421460999702454947161309184*t) :=
  retains ⟨⟨125725136747920421460999702454947064454061,125725136747920421460999702454947161309184,5040368888782875344934003960956932374571,5040368888782875344934003960956936257536⟩,List.mem_of_getElem? (i:=218) rfl,t,rfl,rfl⟩

theorem one (t : Nat) : AutoRank.Edge rows (43+147456*t) (1+6144*t) :=
  retains ⟨⟨1,6144,43,147456⟩,List.mem_of_getElem? (i:=261) rfl,t,rfl,rfl⟩

theorem bottleneck : AutoRank.Edge rows 170517 43 :=
  includes ⟨⟨43,6144,170517,23887872⟩,List.mem_of_getElem? (i:=9) rfl,0,rfl,rfl⟩

/-- Necessary lower bounds for these particular rows with a unit-or-higher
    destination weight on 170517. This is not a minimum over other routes. -/
theorem necessary (u v : Nat)
    (outgoing : 4096 * (2 * 170517 + 1) < 729 * (u * (2 * 43 + 1)))
    (incoming : 4096 * (u * (2 * 5040368888782875344934003960956932374571 + 1)) < 729 * (v * (2 * 125725136747920421460999702454947064454061 + 1))) :
    22025 ≤ u ∧ 4962 ≤ v := by omega

theorem ceiling (u : Nat)
    (incoming : 4096 * (u * (2 * 5040368888782875344934003960956932374571 + 1)) < 729 * (3 * (2 * 125725136747920421460999702454947064454061 + 1))) :
    u ≤ 13 := by omega

theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel
theorem contraction {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e
theorem strict {i j : Nat} (e : AutoRank.Edge rows j i) : rank j < rank i :=
  AutoRank.strict checked e
theorem wf391 : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle391 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i

def away (r : Four.Row) : Bool :=
  let m := Nat.gcd r.s 2048
  decide (r.b%m ≠ 43%m ∧ r.b%m ≠ 217%m ∧ r.b%m ≠ 1557%m)
theorem awayNew : extra.all away = true := by decide +kernel

theorem noReentry {i j : Nat} (e : AutoRank.Edge extra j i) :
    ¬Target j ∧ ¬P53Local376.Target j := by
  obtain ⟨r,mem,t,rfl,rfl⟩ := e
  have ok := List.all_eq_true.mp awayNew r mem
  simp only [away,decide_eq_true_eq] at ok
  exact ⟨Four.affineAvoid ok.1,fun h => h.elim (Four.affineAvoid ok.2.1) (Four.affineAvoid ok.2.2)⟩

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

end P53Local43
