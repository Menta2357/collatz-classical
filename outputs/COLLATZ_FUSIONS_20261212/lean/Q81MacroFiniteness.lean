import Q81HardMacroGraph

namespace CollatzCharacterBridge.Q81MacroFiniteness

open Q81HardMacroGraph (Edge)

set_option maxHeartbeats 650000

private def Walk (N root finish count : Nat) : Prop :=
  ∃ path : Nat→Nat, path 0=root ∧ path count=finish ∧
    (∀ i<count, Edge N (path i) (path (i+1))) ∧ (∀ i≤count, path i<6*N)

private theorem addEdge {N r x y d : Nat} (old : Walk N r x d) (edge : Edge N x y)
    (width : y<6*N) : Walk N r y (d+1) := by
  obtain ⟨p,h0,endpt,trail,band⟩ := old
  let tail (i : Nat) := if i≤d then p i else y
  have early {i : Nat} (h : i≤d) : tail i=p i := by simp [tail,h]
  have final : tail (d+1)=y := by simp [tail,show ¬d+1≤d by omega]
  refine ⟨tail,(early (Nat.zero_le d)).trans h0,final,?_,?_⟩
  · intro i hi
    by_cases small : i<d
    · rw [early (by omega : i≤d),early (by omega : i+1≤d)]
      exact trail i small
    rw [show i=d by omega,early (Nat.le_refl d),endpt,final]
    exact edge
  · intro i hi
    by_cases small : i≤d
    · rw [early small]; exact band i small
    rw [show i=d+1 by omega,final]
    exact width

private theorem finiteFit (n : Nat) (f : Nat→Nat) (fit : ∀ i≤n, f i<n)
    (unique : ∀ i≤n, ∀ j≤n, f i=f j → i=j) : False := by
  induction n generalizing f with
  | zero => have no := fit 0 (by decide); omega
  | succ n ih =>
    let g (i : Nat) := if f i<f (n+1) then f i else f i-1
    have avoid (i : Nat) (hi : i≤n) : f i≠f (n+1) := by
      intro eq
      have impossible := unique i (by omega) (n+1) (by omega) eq
      omega
    apply ih g
    · intro i hi
      have h := fit i (by omega)
      have lastFit := fit (n+1) (by omega)
      have ne := avoid i hi
      dsimp only [g]
      split <;> omega
    · intro i hi j hj eq
      have neI := avoid i hi
      have neJ := avoid j hj
      dsimp only [g] at eq
      have same : f i=f j := by split at eq <;> split at eq <;> omega
      exact unique i (by omega) j (by omega) same

/-- Each prefix can be parsed by replacing the last four raw edges
when the last endpoint is hard. There is no need to choose compatible
parsings for distinct prefixes. -/
private theorem parsedPrefixes {N : Nat} {raw : Nat→Nat} (bound : ∀ i, raw i<6*N)
    (parse : ∀ i, Edge N (raw i) (raw (i+1)) ∨
      ∃ j, j+4=i+1 ∧ Edge N (raw j) (raw (i+1))) :
    ∀ n, ∃ d, n≤4*d ∧ Walk N (raw 0) (raw n) d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨0,by omega,fun _ => raw 0,rfl,rfl,fun _ h => by omega,
        fun i hi => bound 0⟩
    | succ m =>
      rcases parse m with step|⟨j,word,block⟩
      · obtain ⟨d,time,path⟩ := ih m (by omega)
        exact ⟨d+1,by omega,addEdge path step (bound (m+1))⟩
      · obtain ⟨d,time,path⟩ := ih j (by omega)
        exact ⟨d+1,by omega,addEdge path block (bound (m+1))⟩

/-- A raw history inside the band cannot stay there for the indicated
finite horizon if every endpoint parses as a legal edge or a hard macro. -/
theorem impossible_raw {N : Nat} {raw : Nat→Nat} (root : raw 0%3=0)
    (bound : ∀ i, raw i<6*N)
    (parse : ∀ i, Edge N (raw i) (raw (i+1)) ∨
      ∃ j, j+4=i+1 ∧ Edge N (raw j) (raw (i+1))) : False := by
  obtain ⟨d,time,path,h0,_,trail,band⟩ := parsedPrefixes bound parse (24*N)
  have short : 6*N≤d := by omega
  have rootP : path 0%3=0 := by rw [h0]; exact root
  have unique := Q81HardMacroGraph.rooted_injective rootP trail
  exact finiteFit (6*N) path (fun i hi => band i (by omega))
    (fun i hi j hj eq => unique i (by omega) j (by omega) eq)

end CollatzCharacterBridge.Q81MacroFiniteness
