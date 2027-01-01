import AffineGapUniversalLiftV2
namespace AffineGapUniversalV2
open TerrasClock AffineGapUniversalLiftV2
set_option maxHeartbeats 600000
private theorem pow3odd (j : Nat) : 3^j%2=1 := by
  induction j with
  | zero=>decide
  | succ j ih=>rw [Nat.pow_succ,Nat.mul_mod,ih]
def delta (p : Nat) := if p%2=1 then 1 else 0
theorem stepPrefix (p a s t : Nat) :
    shortcut (X p a (s+2*t))=X (shortcut (X p a s)) (a+delta (X p a s)) t := by
  have E : X p a (s+2*t)=X p a s+2*(3^a*t) := by
    unfold X
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^a) 2]
  rw [E]
  let y:=X p a s
  change shortcut (y+2*(3^a*t))=X (shortcut y) (a+delta y) t
  have M : (y+2*(3^a*t))%2=y%2 := Nat.add_mul_mod_self_left .. 
  by_cases Y : y%2=1
  · unfold shortcut X delta
    rw [M,if_pos Y,if_pos Y,if_pos Y,Nat.pow_add]
    change (3*(y+2*(3^a*t))+1)/2=(3*y+1)/2+(3^a*3)*t
    rw [Nat.mul_add,show 3*y+3*(2*(3^a*t))+1=3*y+1+2*((3^a*3)*t) by ac_rfl,Nat.add_mul_div_left _ _ (by decide)]
  · unfold shortcut X delta
    rw [M,if_neg Y,if_neg Y,if_neg Y,Nat.add_zero,Nat.add_mul_div_left _ _ (by decide)]
private theorem ordered (p q a b : Nat) (AB : a≤b) :
    ∃ k l t0 : Nat, t0<2^l ∧ ∀ t,
      orbit (X p a (t0+2^l*t)) k=orbit (X q b (t0+2^l*t)) k := by
  let s:=if q%2=1 then 0 else 1
  have sl : s<2 := by unfold s; split <;> decide
  have Q : X q b s%2=1 := by
    unfold X s
    by_cases Q : q%2=1
    · simp [Q]
    · rw [if_neg Q,Nat.mul_one,Nat.add_mod,pow3odd]
      omega
  have DQ : delta (X q b s)=1 := by unfold delta; rw [if_pos Q]
  have DP : delta (X p a s)≤1 := by unfold delta; split <;> decide
  let p' := shortcut (X p a s)
  let q' := shortcut (X q b s)
  have Q3 : q'%3≠0 := by
    have E : 2*q'=3*(X q b s)+1 := by unfold q' shortcut; rw [if_pos Q]; omega
    omega
  obtain ⟨k,l,t0,lt,F⟩ := good p' q' (a+delta (X p a s)) (b+1) (by omega) (Or.inr Q3)
  refine ⟨1+k,1+l,s+2*t0,?_,?_⟩
  · rw [Nat.pow_add]
    have V := Nat.mul_le_mul_left 2 (show t0+1≤2^l by omega)
    rw [Nat.mul_add,Nat.mul_one] at V
    omega
  · intro t
    have E : s+2*t0+2^(1+l)*t=s+2*(t0+2^l*t) := by rw [Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [E,orbit_add,orbit_add]
    change orbit (shortcut (X p a (s+2*(t0+2^l*t)))) k=orbit (shortcut (X q b (s+2*(t0+2^l*t)))) k
    rw [stepPrefix,stepPrefix,DQ]
    exact F t
theorem universal (p q a b : Nat) :
    ∃ k l t0 : Nat, t0<2^l ∧ ∀ t,
      orbit (X p a (t0+2^l*t)) k=orbit (X q b (t0+2^l*t)) k := by
  by_cases AB : a≤b
  · exact ordered p q a b AB
  · obtain ⟨k,l,t0,lt,F⟩ := ordered q p b a (by omega)
    exact ⟨k,l,t0,lt,fun t=>(F t).symm⟩
end AffineGapUniversalV2
