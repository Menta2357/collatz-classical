import RedV45SecondHeight
namespace RedV47
set_option maxHeartbeats 1500000
def rank (d c : Nat) := if d=0 then 8*c+9 else 4*c+2*3^d
def bit (d c : Nat) : Nat :=
  if c=0 then (if d=0 then 0 else 1) else
  if c%2=0 ∨ d=0 then 0 else 1
-- sign false = positive offset; true = negative offset.
def next (d c : Nat) : Bool × Nat × Nat :=
  if c=0 then (if d=0 then (false,0,0) else (true,d,(3^d-1)/2))
  else if c%2=0 then (false,d,c/2)
  else if d=0 then (false,1,(3*c+1)/2)
  else if 3^(d-1)≤c then (false,d-1,(c-3^(d-1))/2)
  else (true,d-1,(3^(d-1)-c)/2)

theorem progress (d c : Nat) (notDone:d≠0 ∨ c≠0) :
    let Q:=next d c
    (Q.1=true ∧ 0<Q.2.2) ∨ (Q.1=false ∧ rank Q.2.1 Q.2.2 < rank d c) := by
  by_cases hc:c=0
  · have hd:d≠0 := by omega
    have H:3≤3^d := by
      have := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤d by omega)
      exact this
    simp [next,hc,hd]
    omega
  by_cases he:c%2=0
  · rw [next,if_neg hc,if_pos he]
    right
    refine ⟨rfl,?_⟩
    change rank d (c/2)<rank d c
    by_cases D:d=0 <;> simp only [rank,D,if_true,if_false] <;> omega
  by_cases hd:d=0
  · subst d
    rw [next,if_neg hc,if_neg he,if_pos rfl]
    right
    refine ⟨rfl,?_⟩
    change rank 1 ((3*c+1)/2)<rank 0 c
    simp [rank]
    omega
  have P:3^d=3^(d-1)*3 := by
    conv => lhs;rw [show d=(d-1)+1 by omega,Nat.pow_succ]
  have O:=RedV45.powOdd (d-1)
  have PP:0<3^(d-1) := Nat.pow_pos (by decide)
  by_cases H:3^(d-1)≤c
  · rw [next,if_neg hc,if_neg he,if_neg hd,if_pos H]
    right
    refine ⟨rfl,?_⟩
    change rank (d-1) ((c-3^(d-1))/2)<rank d c
    unfold rank
    rw [if_neg hd]
    split
    · rename_i Z
      have D:d=1 := by omega
      subst d
      simp only [Nat.sub_self,Nat.pow_zero,Nat.pow_one] at *
      omega
    · rw [P];omega
  · rw [next,if_neg hc,if_neg he,if_neg hd,if_neg H]
    left
    refine ⟨rfl,?_⟩
    change 0<(3^(d-1)-c)/2
    omega
#print axioms progress
end RedV47
