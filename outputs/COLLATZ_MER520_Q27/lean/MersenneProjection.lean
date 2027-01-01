import MersenneOddBudget

namespace MersenneProjection
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add oddCount oddCount_add shortcut)
open MersenneFirstGate (Paid Source)
open MersenneOddBudget
set_option maxHeartbeats 1500000

/-- After the r excess odd steps, there are m+1 odd and e even steps left.
    The displacement B in n+1=2^(e+1)*S-B is between 0 and 2^e-1. -/
theorem center {m n t : Nat} (count : oddCount n t=m+1)
    (last : orbit n t+1=3^(m+1)) :
    ∃ e, t=m+1+e ∧ n+1 ≤ 2*2^e*2^m ∧ 2*2^e*2^m ≤ n+2^e := by
  obtain ⟨e,te,lo,hi⟩ := bounds n t
  rw [count] at te lo hi
  rw [last] at lo hi
  have eq : 2^t*3^(m+1)=3^(m+1)*(2*2^e*2^m) := by
    rw [te,pow_add,pow_succ (2:Nat) m]
    ring
  rw [eq] at lo hi
  have pos : 0 < (3:Nat)^(m+1) := by positivity
  exact ⟨e,te,Nat.le_of_mul_le_mul_left lo pos,Nat.le_of_mul_le_mul_left hi pos⟩

private theorem project_bounds {m e r n s q : Nat} (sp : 1 ≤ s)
    (digits : 2^m=s+3^r*(27*q)) (lo : n+1 ≤ 2*2^e*2^m)
    (hi : 2*2^e*2^m ≤ n+2^e) :
    ∃ a, 2*s ≤ a+1 ∧ a+1 ≤ 2*2^e*s ∧ n=a+3^r*(2*2^e*(27*q)) := by
  have eq : 2*2^e*2^m=2*2^e*s+3^r*(2*2^e*(27*q)) := by rw [digits]; ring
  have one := Nat.one_le_pow e 2 (by decide)
  have pay : 2*s+2^e ≤ 2*2^e*s+1 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le one
    rw [hd]
    nlinarith only [Nat.mul_le_mul_left d (show 1 ≤ 2*s by omega)]
  exact ⟨n-3^r*(2*2^e*(27*q)),by omega,by omega,by omega⟩

/-- The smaller physical path is obtained by exact integer translation. -/
theorem project {m p k r s q : Nat} (sp : 1 ≤ s)
    (digits : 2^m=s+3^r*(27*q)) (count : oddCount p k=r+(m+1))
    (last : orbit p k+1=3^(m+1)) :
    ∃ x l, 0<x ∧ p%27=x%27 ∧ (x+1)*2^m ≤ (p+1)*s ∧ 2*s ≤ orbit x l+1 := by
  obtain ⟨l,le,c⟩ := split_prefix (p:=p) (k:=k) (r:=r) (by omega)
  have split : k=l+(k-l) := by omega
  have h := oddCount_add p l (k-l)
  rw [←split,c,count] at h
  have suffix : oddCount (orbit p l) (k-l)=m+1 := by omega
  have endpt : orbit (orbit p l) (k-l)+1=3^(m+1) := by rw [←orbit_add,←split,last]
  obtain ⟨e,_,lo,hi⟩ := center suffix endpt
  obtain ⟨a,low,high,eq⟩ := project_bounds sp digits lo hi
  rw [←c] at eq
  obtain ⟨x,pos,hx,meet,cx⟩ := translate (by omega : 0<a) eq
  obtain ⟨_,_,lb,_⟩ := bounds x l
  rw [cx,c,meet] at lb
  refine ⟨x,l,pos,?_,?_,by rw [meet]; exact low⟩
  · rw [hx,show 2^l*(2*2^e*(27*q))=27*(2^l*(2*2^e*q)) by ring]
    omega
  · have cost := Nat.mul_le_mul_right (27*q) (lb.trans (Nat.mul_le_mul_left (2^l) high))
    rw [digits,hx]
    nlinarith only [cost]

private theorem tiny {x : Nat} (h : x≤5) (l : Nat) : orbit x l ≤ 8 := by
  have inv : orbit x l ≤ 5 ∨ orbit x l=8 := by
    induction l with
    | zero => exact Or.inl h
    | succ l ih =>
      rw [TerrasClock.orbit_succ]
      unfold shortcut
      split <;> omega
  omega

private theorem twenty (l : Nat) : orbit 20 l ≤ 20 := by
  have inv : orbit 20 l ≤ 5 ∨ orbit 20 l=8 ∨ orbit 20 l=10 ∨ orbit 20 l=20 := by
    induction l with
    | zero => exact Or.inr (Or.inr (Or.inr rfl))
    | succ l ih =>
      rw [TerrasClock.orbit_succ]
      unfold shortcut
      split <;> omega
  omega

/-- Residue 7 forces a disjoint test. Residue 16 includes the shared phase. -/
theorem obstruction {m i k p b s q : Nat} (entry : 9*i+7=2^m)
    (phase : s=7 ∨ s=16) (digits : 2^m=s+3^(b+3)*q)
    (src : Source i p) (meet : orbit p k=orbit (Y i) m) :
    m+1+b < oddCount p k := by
  have floor := many_odd entry src meet
  by_contra ht
  let r := oddCount p k-(m+1)
  have count : oddCount p k=r+(m+1) := by dsimp [r]; omega
  have le : r ≤ b := by omega
  have dg : 2^m=s+3^r*(27*(3^(b-r)*q)) := by
    have ex : b+3=r+(b-r)+3 := by omega
    rw [digits,ex,pow_add,pow_add]
    ring
  have last : orbit p k+1=3^(m+1) := by rw [meet,anchor entry]
  obtain ⟨x,l,_,modulo,cost,reach⟩ := project (by omega) dg count last
  have small := (source_bound entry src).2
  have sx : x+1 < 3*s := by
    refine Nat.lt_of_mul_lt_mul_right (show (x+1)*2^m < 3*s*2^m from ?_)
    calc
      _ ≤ _ := cost
      _ < 3*2^m*s := Nat.mul_lt_mul_of_pos_right small (by omega)
      _ = _ := by ring
  have low : 3*(p+1)<2^m ∨ p%27=20 := by
    rcases src with ⟨_,price⟩ | ⟨j,lt,rfl | rfl⟩
    · exact .inl (by omega)
    · exact .inl (by unfold X; omega)
    · exact .inr (by unfold Y; omega)
  rcases low with low | hy
  · have bound : 3*(x+1) < s := by
      refine Nat.lt_of_mul_lt_mul_right (show 3*(x+1)*2^m < s*2^m from ?_)
      calc
        _ = 3*((x+1)*2^m) := by ring
        _ ≤ 3*((p+1)*s) := Nat.mul_le_mul_left _ cost
        _ = 3*(p+1)*s := by ring
        _ < 2^m*s := Nat.mul_lt_mul_of_pos_right low (by omega)
        _ = _ := by ring
    have top := tiny (show x≤5 by omega) l
    omega
  · have ex : x=20 := by omega
    rw [ex] at reach
    have top := twenty l
    omega

end MersenneProjection
