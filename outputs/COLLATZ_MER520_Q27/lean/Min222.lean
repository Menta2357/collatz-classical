import Min221
import Min177
namespace Min222
open Min176 Min177 Component159
theorem run (i m k a : Nat) (h : 9*i+7=2^m) (ha : m+1=k+a) :
 walk (16*i+11) (k+3)+1=3^k*2^a ∧ odds (16*i+11) (k+3)=k+2 := by
 induction k generalizing a with
 | zero =>
   have ha' : a=m+1 := by omega
   have x : walk (16*i+11) 1=24*i+17 := by rw [last];simp only [walk,T];split <;> omega
   have y : walk (16*i+11) 2=36*i+26 := by rw [last,x];unfold T;split <;> omega
   have z : walk (16*i+11) 3=18*i+13 := by rw [last,y];unfold T;split <;> omega
   simp only [Nat.zero_add,z,ha',Nat.pow_succ,Nat.pow_zero,Nat.one_mul,odds,x,y,show walk (16*i+11) 0=16*i+11 from rfl] <;> omega
 | succ k ih =>
   obtain ⟨u,v⟩ := ih (a+1) (by omega)
   rw [Nat.pow_succ,← Nat.mul_assoc] at u
   have odd : walk (16*i+11) (k+3)%2=1 := by omega
   rw [show k+1+3=k+3+1 by omega,odds,v,odd,last,Nat.pow_succ, Nat.mul_right_comm (3^k) 3 (2^a)]
   unfold T;rw [if_pos odd];omega
theorem cut (i m k a l d : Nat) (h : 9*i+7=2^m) (ha : m+1=k+a)
 (dv : 3^d ∣ 2^l*walk (16*i+11) (k+3)+1)
 (pr : 2^(k+3)*3^d > 2^(d+l)*3^(odds (16*i+11) (k+3))) :
 ∃ q, d=k+q ∧ 0<l ∧ l<q ∧ q<a ∧ 3^k ∣ 2^l-1 := by
 obtain ⟨u,v⟩ := run i m k a h ha
 rw [v] at pr
 exact Min221.window k a l d _ u dv pr
end Min222
open Min176 Min177
theorem Min222.first (i t : Nat) (h : 9*i+7=2^(18*t+16)) :
 3 ∣ 2^0*walk (16*i+11) 0 + 1 ∧
 2^0*3^1 > 2^(1+0)*3^(odds (16*i+11) 0) := by
 have md : 2^(18*t+16)%27=7 := by
   clear h; induction t with
   | zero => decide
   | succ t ih =>
     rw [show 18*(t+1)+16=18*t+16+18 by omega,Nat.pow_add,Nat.mul_mod,ih]
 rw [← h] at md
 constructor
 · rw [Nat.dvd_iff_mod_eq_zero];simp only [walk,Nat.pow_zero,Nat.one_mul];omega
 · simp only [odds];decide
