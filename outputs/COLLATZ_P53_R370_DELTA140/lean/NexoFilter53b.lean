import NexoPrice52
namespace NexoFilter53
open CentralBridge CollatzCharacterBridge.CoberturaInverted K2Origin112
open P53Balance (newRank NewDown)
open NexoRest51 NexoPrice52
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192
def Child (z j : Nat) := j=NexoCorridor50.J z ∨
  ∃ n ∈ leftRows, j=NexoMatch42.label NexoBase43.v n z
def Blocked (j : Nat) := ¬ LiveNow j ∨ K17FirstTwo.Candidate j
theorem drop (i z j : Nat) (r : Root i z) (e : Child z j) : NewDown i j := by
  rcases e with h | ⟨n,hn,h⟩
  · exact Eq.mpr (congrArg (NewDown i) h) (jDown i z r)
  · exact Eq.mpr (congrArg (NewDown i) h) (rowsDown i z n r hn)
theorem recover (rem : Outside) (i z : Nat) (r : Root i z) (ih : Below Corridor i)
    (p : ∀ j, Child z j → Blocked j → Transfer j) : Transfer i := by
  have pay : ∀ j, Child z j → Transfer j := by
    intro j e
    by_cases l : LiveNow j
    · by_cases c : K17FirstTwo.Candidate j
      · exact p j e (.inr c)
      · apply K2Band.cone Corridor phase (extra rem) i ih j l c
        have h := drop i z j r e
        unfold NewDown at h
        omega
    · exact p j e (.inl l)
  exact step rem i z r ih ⟨pay _ (.inl rfl),fun n h => pay _ (.inr ⟨n,h,rfl⟩)⟩
theorem obstruction (rem : Outside) (fail : ¬K2Golden149.Remaining) :
    ∃ i z j, LiveNow i ∧ Root i z ∧ ¬Transfer i ∧ Child z j ∧
      NewDown i j ∧ Blocked j ∧ ¬Transfer j := by
  classical
  by_contra no
  apply fail
  have aux : ∀ b i, LiveNow i → Corridor i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i li ci hi
      obtain ⟨z,h⟩ := ci
      by_contra bad
      apply bad
      apply recover rem i z h
      · intro j lj cj lt
        exact ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      · intro j e v
        by_contra badj
        exact no ⟨i,z,j,li,h,bad,e,drop i z j h e,v,badj⟩
  intro i li old
  by_cases ci : Corridor i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
end NexoFilter53
