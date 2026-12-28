import Lean
namespace RedV45
set_option maxHeartbeats 1500000
def base (d c : Nat) : Nat := if d=0 then 7*c+2 else 4*c+2*3^d
def rank (d c : Nat) : Nat :=
  if d=1 ∧ c=2 then 0 else
  if d=2 ∧ c=1 then 1 else
  if d=1 ∧ c=1 then 2 else
  if d=0 ∧ c=1 then 3 else base d c
def step (d c : Nat) : Nat × Nat :=
  if c%2=0 then (d,c/2) else
  if d=0 then (1,(3*c-1)/2) else
  if d=1 ∧ c=1 then (2,1) else
  (d-1,(c+3^(d-1))/2)
theorem rank_le (d c : Nat) : rank d c≤base d c := by
  unfold rank
  split
  · next H => obtain ⟨rfl,rfl⟩:=H;decide
  split
  · next H => obtain ⟨rfl,rfl⟩:=H;decide
  split
  · next H => obtain ⟨rfl,rfl⟩:=H;decide
  split
  · next H => obtain ⟨rfl,rfl⟩:=H;decide
  · exact Nat.le_refl _
theorem step_pos (d c : Nat) (hc:0<c) : 0<(step d c).2 := by
  unfold step
  split
  · omega
  split
  · omega
  split
  · decide
  · have H : 0<3^(d-1) := Nat.pow_pos (by decide)
    omega
theorem rankDec (d c : Nat) (hc:0<c) (target : ¬(d=1 ∧ c=2)) :
    rank (step d c).1 (step d c).2 < rank d c := by
  by_cases a : d=2 ∧ c=1
  · obtain ⟨rfl,rfl⟩:=a;decide
  by_cases b : d=1 ∧ c=1
  · obtain ⟨rfl,rfl⟩:=b;decide
  by_cases z : d=0 ∧ c=1
  · obtain ⟨rfl,rfl⟩:=z;decide
  have E : rank d c=base d c := by simp [rank,target,a,b,z]
  rw [E]
  apply Nat.lt_of_le_of_lt (rank_le _ _)
  by_cases he : c%2=0
  · rw [step,if_pos he]
    change base d (c/2)<base d c
    unfold base
    split <;> omega
  by_cases hd : d=0
  · subst d
    have H : 3≤c := by omega
    rw [step,if_neg he,if_pos rfl]
    change base 1 ((3*c-1)/2)<base 0 c
    simp [base]
    omega
  rw [step,if_neg he,if_neg hd,if_neg b]
  change base (d-1) ((c+3^(d-1))/2)<base d c
  by_cases h1 : d=1
  · subst d
    have H : 3≤c := by omega
    simp [base]
    omega
  · have h2 : 0<d-1 := by omega
    rw [base,if_neg (by omega),base,if_neg hd]
    have E3 : 3^d=3^(d-1)*3 := by
      calc
        3^d=3^((d-1)+1) := congrArg (fun x : Nat => (3:Nat)^x) (by omega)
        _=3^(d-1)*3 := Nat.pow_succ 3 (d-1)
    rw [E3]
    omega
def run (p : Nat × Nat) : Nat → Nat × Nat
| 0 => p
| n+1 => run (step p.1 p.2) n
theorem terminationByRank (z : Nat) :
    ∀ d c : Nat, 0<c → rank d c=z → ∃ n : Nat, run (d,c) n=(1,2) := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro d c hc H
    by_cases target : d=1 ∧ c=2
    · obtain ⟨rfl,rfl⟩:=target
      exact ⟨0,rfl⟩
    · have R := rankDec d c hc target
      rw [H] at R
      obtain ⟨n,N⟩:=ih _ R (step d c).1 (step d c).2 (step_pos d c hc) rfl
      refine ⟨n+1,?_⟩
      exact N
theorem termination (d c : Nat) (hc:0<c) : ∃ n : Nat, run (d,c) n=(1,2) :=
  terminationByRank (rank d c) d c hc rfl
#print axioms rankDec
#print axioms termination
end RedV45
