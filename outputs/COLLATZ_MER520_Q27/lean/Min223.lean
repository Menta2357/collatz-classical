import Min222
namespace Min223
open Component159 Min176 Min177
theorem early (i j : Nat) (hj : j<3) :
 odds (16*i+11) j=j ∧ 2^j*(walk (16*i+11) j+1)=3^j*(16*i+12) := by
 have x : walk (16*i+11) 1=24*i+17 := by rw [last];simp only [walk,T];split <;> omega
 have y : walk (16*i+11) 2=36*i+26 := by rw [last,x];unfold T;split <;> omega
 have z : walk (16*i+11) 0=16*i+11 := rfl
 rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
  simp only [odds,x,y,z,Nat.pow_succ,Nat.pow_zero] <;> first | exact ⟨True.intro,True.intro⟩ | omega
theorem bound (i m j l d : Nat) (h : 9*i+7=2^m) (hj : j≤m+4)
 (dv : 3^d ∣ 2^l*walk (16*i+11) j+1)
 (pr : 2^j*3^d > 2^(d+l)*3^(odds (16*i+11) j)) :
 l<d ∧ d≤m := by
 by_cases e : j<3
 · obtain ⟨eq,u⟩ := early i j e
   rw [eq,Nat.pow_add] at pr
   have lt : l<d := by
     apply Classical.byContradiction;intro bad
     have aa : 3^d ≤ 2^d*2^l := by
       apply Nat.le_trans _ (Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_right (by decide) (by omega : d≤l)))
       rw [← Nat.mul_pow];exact Nat.pow_le_pow_left (by decide) _
     have bb := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) j) aa
     rw [Nat.mul_comm (3^j)] at bb
     omega
   have a := Nat.le_of_dvd (show 0<2^l*walk (16*i+11) j+1 by omega) dv
   have b : 3^d ≤ 2^l*(walk (16*i+11) j+1) := by
     rw [Nat.mul_add,Nat.mul_one];have := Nat.one_le_pow l 2 (by decide);omega
   have c := Nat.mul_le_mul_left (2^j) b
   rw [Nat.mul_left_comm (2^j) (2^l),u] at c
   have f : 2^d<16*i+12 := by
     apply Nat.lt_of_mul_lt_mul_left (a:=2^l*3^j)
     rw [← Nat.mul_assoc] at c
     rw [Nat.mul_comm (2^l*3^j),← Nat.mul_assoc]
     exact Nat.lt_of_lt_of_le pr c
   refine ⟨lt,?_⟩
   apply Classical.byContradiction;intro bad
   have z := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+1≤d)
   rw [Nat.pow_succ] at z;omega
 · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 3≤j)
   rw [Nat.add_comm] at hk
   subst j
   obtain ⟨q,r,_,s,t,_⟩ := Min222.cut i m k (m+1-k) l d h (by omega) dv pr
   omega
end Min223
