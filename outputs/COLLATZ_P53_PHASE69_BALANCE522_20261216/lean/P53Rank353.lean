import P53Extended37

namespace P53Local353
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def extra : List Four.Row := [
  ⟨39,2048,2881,147456⟩,
  ⟨39,2048,23053,1179648⟩,
  ⟨39,2048,2877,147456⟩,
  ⟨39,2048,61369,3145728⟩]
def rows := P53Local345.allRows ++ extra
def weights (w : Nat) : List AutoRank.Sector := ⟨2048,39,w⟩ :: P53Local345.weights
def R (w : Nat) := AutoRank.rank (weights w)
def rank := R 8730
def Valid (w : Nat) : Prop :=
  ∀ {i j : Nat}, AutoRank.Edge rows j i → 4096 * R w j < 729 * R w i

theorem size353 : rows.length = 353 := by
  rw [rows,List.length_append,P53Local345.size349]
  decide +kernel

/-- Harder than checking a single weight. Charge every destination at the
    upper endpoint, but credit the origin only at the lower endpoint. -/
def worst (e : Four.Row) : Bool :=
  let v := AutoRank.high (weights 689562) e.b e.s
  let w := AutoRank.low (weights 8730) e.a e.d
  decide (4096*(v*(2*e.b+1)) < 729*(w*(2*e.a+1))) &&
  decide (4096*(v*(2*e.s)) ≤ 729*(w*(2*e.d)))

theorem worstChecked : rows.all worst = true := by decide +kernel

theorem envelope {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096 * R 689562 j < 729 * R 8730 i := by
  obtain ⟨r,mem,t,rfl,rfl⟩ := e
  have good := List.all_eq_true.mp worstChecked r mem
  simp only [worst, Bool.and_eq_true, decide_eq_true_eq] at good
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096
    (Nat.mul_le_mul_right _ (AutoRank.upper (weights 689562) r.b r.s t))) ?_
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729
    (Nat.mul_le_mul_right _ (AutoRank.lower (weights 8730) r.a r.d t)))
  have hs := Nat.mul_le_mul_right t good.2
  rw [Nat.mul_assoc 4096, Nat.mul_assoc 729] at hs
  rw [AutoRank.expand,AutoRank.expand,Nat.mul_add 4096,Nat.mul_add 729]
  exact Nat.add_lt_add_of_lt_of_le good.1 hs

theorem splitR (w i : Nat) : R w i =
    max (if i%2048=39 then w else 1) (AutoRank.wt P53Local345.weights i) * (2*i+1) := by
  simp only [R,AutoRank.rank,weights,AutoRank.wt,AutoRank.bound,decide_eq_true_eq]

theorem mono {w v : Nat} (h : w ≤ v) (i : Nat) : R w i ≤ R v i := by
  rw [splitR,splitR]
  apply Nat.mul_le_mul_right
  split <;> omega

theorem within {w : Nat} (lo : 8730 ≤ w) (hi : w ≤ 689562) : Valid w := by
  intro i j e
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (mono hi j))
    (Nat.lt_of_lt_of_le (envelope e) (Nat.mul_le_mul_left _ (mono lo i)))

theorem edgeNew (r : Four.Row) (mem : r ∈ extra) (t : Nat) :
    AutoRank.Edge rows (r.b+r.s*t) (r.a+r.d*t) :=
  ⟨r,List.mem_append_right _ mem,t,rfl,rfl⟩

theorem criticalOut : AutoRank.Edge rows 61369 39 :=
  edgeNew ⟨39,2048,61369,3145728⟩ (List.mem_of_getElem? (i:=3) rfl) 0

theorem criticalIn : AutoRank.Edge rows 2703399 18773 :=
  ⟨⟨18773,196608,2703399,28311552⟩,List.mem_of_getElem? (i:=115) rfl,0,rfl,rfl⟩

theorem interval (w : Nat) : Valid w ↔ 8730 ≤ w ∧ w ≤ 689562 := by
  refine ⟨fun h => ?_,fun h => within h.1 h.2⟩
  have lo := h criticalOut
  have hi := h criticalIn
  rw [splitR,splitR,if_neg (by decide : ¬61369%2048=39),if_pos (by decide : 39%2048=39),
    show AutoRank.wt P53Local345.weights 61369=1 by decide,
    show AutoRank.wt P53Local345.weights 39=1 by decide] at lo
  rw [splitR,splitR,if_pos (by decide : 2703399%2048=39),if_neg (by decide : ¬18773%2048=39),
    show AutoRank.wt P53Local345.weights 2703399=1 by decide,
    show AutoRank.wt P53Local345.weights 18773=557918780 by decide] at hi
  omega

theorem checked : rows.all (AutoRank.check (weights 8730)) = true := by decide +kernel

theorem contraction {i j : Nat} (e : AutoRank.Edge rows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction checked e

theorem strict {i j : Nat} (e : AutoRank.Edge rows j i) :
    rank j < rank i := AutoRank.strict checked e

theorem wf : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked

theorem noCycle353 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge rows) i i :=
  AutoRank.noCycle checked i
end P53Local353
