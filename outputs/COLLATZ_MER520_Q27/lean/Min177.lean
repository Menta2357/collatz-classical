import Min176
namespace Min177
open Component159 Min176
def odds (v : Nat) : Nat → Nat
 | 0 => 0
 | p+1 => odds v p + walk v p % 2
theorem last (v p : Nat) : walk v (p+1)=T (walk v p) := by
 induction p generalizing v with
 | zero => rfl
 | succ p ih => exact ih (T v)
theorem inv (v p c d k z : Nat) (hc : 3^(odds v p) ∣ c)
 (hd : d≤k) (hz : d*z<k) (e : walk v p=k*c+z) : d*c≤v := by
 induction p generalizing c d k z with
 | zero =>
   change v=k*c+z at e
   exact e.symm ▸ (Nat.le_trans (Nat.mul_le_mul_right c hd) (Nat.le_add_right _ _))
 | succ p ih =>
   rw [last] at e
   rw [odds,Nat.pow_add] at hc
   unfold T at e
   split at e
   · rename_i h
     rw [h,Nat.pow_one] at hc
     obtain ⟨m,hm⟩ := hc
     rw [Nat.mul_comm (3^_) 3, Nat.mul_assoc] at hm
     let u:=3^(odds v p)*m
     change c=3*u at hm
     rw [hm,← Nat.mul_assoc,Nat.mul_comm k 3,Nat.mul_assoc] at e
     have a : 3*walk v p+1=6*(k*u)+2*z := by omega
     have zpos : 1≤z := by omega
     have dk : d<k := Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left d zpos) hz
     let w:=(2*z-1)/3
     have ew : 3*w+1=2*z := by unfold w;omega
     have he := congrArg (fun x => d*x) ew
     change d*(3*w+1)=d*(2*z) at he
     rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc, Nat.mul_comm d 3, ← Nat.mul_assoc d 2,Nat.mul_comm d 2,Nat.mul_assoc 2] at he
     rw [hm,← Nat.mul_assoc,Nat.mul_comm d 3]
     have dd := Nat.mul_le_mul_left d (show 2≤z by omega)
     apply ih u (3*d) (2*k) w ⟨m,rfl⟩ (by omega) (by omega)
     rw [Nat.mul_assoc];omega
   · rename_i h
     rw [show walk v p%2=0 by omega,Nat.pow_zero,Nat.mul_one] at hc
     apply ih c d (2*k) (2*z) hc (by omega)
     · rw [← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc];omega
     · rw [Nat.mul_assoc];omega
theorem add (v p r : Nat) : walk v (p+r)=walk (walk v p) r := by
 induction r with
 | zero => rfl
 | succ r ih => rw [← Nat.add_assoc,last,ih,last]
theorem barrier (v b p r : Nat) (hb : 2^r ∣ b+1) (hc : 3^(odds v p) ∣ b)
 (eq : walk v (p+r)=walk b r) : b≤v := by
 rw [add] at eq
 obtain ⟨k,z,e,h⟩ := lift _ _ _ hb eq
 simpa using inv v p b 1 k z hc (by omega) (by simpa) e
end Min177
