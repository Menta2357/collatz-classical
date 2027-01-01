import K2Composite

namespace R370GlobalLeastHard
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open K2Composite K2Delayed
set_option maxHeartbeats 1500000

def Joined (a b : Nat) : Prop := ∃ s t : Nat, orbit a s=orbit b t
def Hard (i : Nat) : Prop := ¬Joined (X i) (Y i)

theorem joinedRefl (a : Nat) : Joined a a := ⟨0,0,rfl⟩
theorem joinedSymm {a b : Nat} (h : Joined a b) : Joined b a := by
  obtain ⟨s,t,e⟩ := h
  exact ⟨t,s,e.symm⟩
theorem joinedTrans {a b c : Nat} (h : Joined a b) (g : Joined b c) : Joined a c := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨u,v,f⟩ := g
  refine ⟨s+u,v+t,?_⟩
  rw [orbit_add a s u,orbit_add c v t,e,←orbit_add b t u,Nat.add_comm t u,orbit_add b u t,f]

theorem joinedTransfer (i : Nat) (h : Joined (X i) (Y i)) : Transfer i := by
  intro hx
  obtain ⟨s,t,e⟩ := h
  have c := (converges_shift (X i) s).mpr hx
  rw [e] at c
  exact (converges_shift (Y i) t).mp c

theorem global_iff : (∀ n : Nat, 0<n→Converges n) ↔ (∀ i,¬Hard i) := by
  classical
  constructor
  · intro h i
    unfold Hard
    intro no
    have a : Converges (X i) := h _ (by unfold X; omega)
    have b : Converges (Y i) := h _ (by unfold Y; omega)
    obtain ⟨s,e⟩ := a
    obtain ⟨t,f⟩ := b
    exact no ⟨s,t,e.trans f.symm⟩
  · intro h
    apply K2Composite.convergence.mpr
    intro i _ _
    exact joinedTransfer i (not_not.mp (h i))

theorem composite_join (r : Route) (v : Nat)
    (hw : Joined (X (L .w v)) (Y (L .w v)))
    (hj : Joined (X (L (leaf r) v)) (Y (L (leaf r) v))) :
    Joined (X (I v)) (Y (I v)) := by
  have k := physical .nine v
  have f := first v
  have g := second r v
  have a1 : Joined (X (I v)) (X (a v)) := ⟨t .nine,0,k.1⟩
  have a2 : Joined (X (a v)) (X (L .w v)) := ⟨2,0,f.1⟩
  have a3 : Joined (Y (L .w v)) (P v) := ⟨0,2,f.2.symm⟩
  have a4 : Joined (P v) (X (L (leaf r) v)) := ⟨p r,x r,g.1⟩
  have a5 : Joined (Y (L (leaf r) v)) (Y (a v)) := ⟨z r,y r,g.2.symm⟩
  have a6 : Joined (Y (a v)) (Y (I v)) := ⟨s .nine,t .nine+s .nine,k.2.symm⟩
  exact joinedTrans a1 (joinedTrans a2 (joinedTrans hw (joinedTrans a3 (joinedTrans a4 (joinedTrans hj (joinedTrans a5 a6))))))

theorem composite_hard (r : Route) (v : Nat) (h : Hard (I v)) :
    Hard (L .w v) ∨ Hard (L (leaf r) v) := by
  classical
  by_cases hw : Hard (L .w v)
  · exact Or.inl hw
  · right
    intro hj
    exact h (composite_join r v (not_not.mp hw) hj)

theorem smaller (r : Leaf) (v : Nat) : L r v<I v := by
  cases r <;> simp only [L,base,step,I,A,D] <;> omega

theorem excludes_least (r : Route) (v : Nat)
    (h : ∀ j<I v,¬Hard j) : ¬Hard (I v) := by
  intro bad
  rcases composite_hard r v bad with b|b
  · exact h _ (smaller .w v) b
  · exact h _ (smaller (leaf r) v) b

theorem universal_select (sel : ∀ i,Hard i→∃ k<i,Hard k) :
    ∀ n : Nat,0<n→Converges n := by
  apply global_iff.mpr
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    obtain ⟨k,lt,b⟩ := sel i h
    exact ih k lt b
end R370GlobalLeastHard
