import Component159
namespace Min176
open Component159
def walk (v : Nat) : Nat → Nat
| 0 => v
| n+1 => walk (T v) n
theorem lift (v b r : Nat) (hb : 2^r ∣ b+1) (eq : walk v r = walk b r) :
    ∃ k z : Nat, v=k*b+z ∧ z<k := by
  induction r generalizing v b with
  | zero => exact ⟨1,0,by simpa [walk] using eq,by decide⟩
  | succ r ih =>
    obtain ⟨m,hm⟩ := hb
    rw [Nat.pow_succ] at hm
    have h : b%2=1 := by rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc] at hm; omega
    have t : 2*T b=3*b+1 := by unfold T;rw [if_pos h];omega
    have div : 2^r ∣ T b+1 := by
      refine ⟨3*m,?_⟩
      rw [← Nat.mul_assoc, Nat.mul_comm (2^r) 3, Nat.mul_assoc]
      rw [Nat.mul_assoc,Nat.mul_comm 2,← Nat.mul_assoc] at hm
      omega
    obtain ⟨k,z,e,hz⟩ := ih (T v) (T b) div eq
    have te := congrArg (fun x => k*x) t
    change k*(2*T b)=k*(3*b+1) at te
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc,← Nat.mul_assoc k 3,Nat.mul_comm k 3,Nat.mul_assoc 3 k b] at te
    change (if v%2=1 then (3*v+1)/2 else v/2)=k*T b+z at e
    split at e
    · rename_i hv
      exact ⟨k,v-k*b,by omega,by omega⟩
    · rename_i hv
      exact ⟨3*k,k+2*z,by rw [Nat.mul_assoc];omega,by omega⟩
end Min176
