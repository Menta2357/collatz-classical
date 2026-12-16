import P28Joint

namespace Phase13
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

/-- All five old weights are unchanged. Both new ones are fixed before any routing. -/
def weights : List AutoRank.Sector :=
  ⟨2048,13,15553⟩ :: ⟨2048,941,3⟩ :: RankSeven.weights
def rank := AutoRank.rank weights

/-- The six guards and the expanded calls to 1075, M32 and 7.
    This list certifies only the rank of the earlier proposed routes. -/
def switches : List Four.Row := [
  ⟨25159693,50331648,1889107,3779136⟩,
  ⟨50325517,100663296,3778675,7558272⟩,
  ⟨100657165,201326592,7557811,15116544⟩,
  ⟨201320461,402653184,15116083,30233088⟩,
  ⟨805300237,805306368,60465715,60466176⟩,
  ⟨402647053,1610612736,30232627,120932352⟩,
  ⟨1207953421,1610612736,11609446921,15479341056⟩,
  ⟨1207953421,1610612736,6530313889,8707129344⟩,
  ⟨1207953421,1610612736,725590431,967458816⟩,
  ⟨12576781,100663296,1888647,15116544⟩,
  ⟨163571725,201326592,24563463,30233088⟩,
  ⟨62908429,402653184,9446919,60466176⟩,
  ⟨666888205,805306368,100146183,120932352⟩,
  ⟨264235021,805306368,5713921137,17414258688⟩,
  ⟨264235021,805306368,548536429221,1671768834048⟩,
  ⟨264235021,805306368,231413806075,705277476864⟩,
  ⟨264235021,805306368,1607040319,4897760256⟩,
  ⟨264235021,805306368,731381905381,2229025112064⟩,
  ⟨264235021,805306368,11427842269,34828517376⟩,
  ⟨12576781,50331648,33995659,136048896⟩,
  ⟨12576781,50331648,26108666713,104485552128⟩,
  ⟨12576781,50331648,611921875,2448880128⟩,
  ⟨12576781,50331648,322329211,1289945088⟩,
  ⟨12576781,50331648,5157267385,20639121408⟩,
  ⟨37742605,50331648,483650875,644972544⟩,
  ⟨37742605,50331648,23215242043,30958682112⟩,
  ⟨37742605,50331648,3264643411,4353564672⟩,
  ⟨37742605,50331648,362738155,483729408⟩,
  ⟨37742605,50331648,2176428933,2902376448⟩,
  ⟨37742605,50331648,11607620979,15479341056⟩,
  ⟨37742605,50331648,725476305,967458816⟩,
  ⟨37742605,50331648,19587860253,26121388032⟩,
  ⟨37742605,50331648,8705715667,11609505792⟩]
def rows252 := switches ++ P28Joint.rows

theorem size252 : rows252.length = 252 := by
  rw [rows252,List.length_append,P28Joint.size]
  rfl

theorem checked252 : rows252.all (AutoRank.check weights) = true := by decide +kernel
theorem wf252 : WellFounded (AutoRank.Edge rows252) := AutoRank.wellFounded checked252
theorem noCycle252 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows252) i i :=
  AutoRank.noCycle checked252 i

/-- Four calls suffice for the entire class, with no case split on the parameter. -/
def uniformRows : List Four.Row := [
  ⟨13,2048,1345,196608⟩,
  ⟨13,2048,24223,3538944⟩,
  ⟨13,2048,2269,331776⟩,
  ⟨13,2048,93,13824⟩]
/-- The two new P28 calls are measured at j19, even after changing sources. -/
def longRows : List Four.Row := [
  ⟨125725136747920421460999702454947064454061,125725136747920421460999702454947161309184,48442178143512370807781249982185205043359,48442178143512370807781249982185242361856⟩,
  ⟨125725136747920421460999702454947064454061,125725136747920421460999702454947161309184,5040368888782875344934003960956932374571,5040368888782875344934003960956936257536⟩]
def rows := longRows ++ (uniformRows ++ rows252)

theorem size : rows.length = 258 := by
  rw [rows,List.length_append,List.length_append,size252]
  rfl

theorem checked : rows.all (AutoRank.check weights) = true := by
  simp only [rows,List.all_append,checked252]
  decide +kernel

theorem contraction {j i : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e
theorem wf : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked
theorem noCycle (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i

theorem priorEdge {j i : Nat} (e : AutoRank.Edge P28Joint.rows j i) :
    AutoRank.Edge rows j i := by
  obtain ⟨r,h,t,hj,hi⟩ := e
  exact ⟨r,List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)),t,hj,hi⟩
theorem uniformEdge {r : Four.Row} (e : r ∈ uniformRows) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_right _ (List.mem_append_left _ e),t,rfl,rfl⟩
theorem longEdge {r : Four.Row} (e : r ∈ longRows) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_left _ e,t,rfl,rfl⟩

theorem critical13 :
    (⟨264235021,805306368,731381905381,2229025112064⟩ : Four.Row) ∈ switches ∧
    729 * (15552 * (2 * 264235021 + 1)) ≤ 4096 * (2 * 731381905381 + 1) := by
  exact ⟨List.mem_of_getElem? (i:=17) rfl,by decide +kernel⟩

theorem critical941 :
    729 * (2 * (2 * 125725136747920421460999702454947064454061 + 1)) ≤ 4096 * (2 * 48442178143512370807781249982185205043359 + 1) := by
  decide +kernel

end Phase13
