import Mer506
namespace Mer507
open TerrasClock Mer498

def height (N : Nat) := 2*oddCount N N.log2
def lifted (N : Nat) := 2^(height N-N.log2)*N

theorem bounds {N : Nat} (pos : 0<N) (up : N≤orbit N N.log2) :
    N.log2≤height N ∧ height N≤2*N.log2 := by
  refine ⟨?_,Nat.mul_le_mul_left 2 (Mer494.odds ..)⟩
  have lo := Nat.log2_self_le (Nat.ne_of_gt pos)
  have a := (Mer479.locate (w:=orbit N N.log2) (Nat.le_refl N.log2)
    ⟨lo,Nat.lt_log2_self,rfl⟩).2
  simp only [Mer479.M,Nat.sub_self,Nat.pow_zero,Nat.mul_one,Mer478.p] at a
  have b : 2^N.log2 < 2^(height N+1) := by
    apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans lo up) a)
    rw [Nat.pow_succ,Nat.mul_comm 2 (3^_),height,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  omega

theorem evenPrefix (N d : Nat) :
    orbit (2^d*N) d=N ∧ oddCount (2^d*N) d=0 := by
  induction d with
  | zero => simp [orbit,oddCount]
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm (2^d) 2,Nat.mul_comm _ 2]
    have s : orbit (2*(2^d*N)) 1 = 2^d*N := by
      change shortcut (2*(2^d*N)) = _
      have := shortcut_even (x:=2*(2^d*N)) (by omega)
      omega
    rw [Nat.add_comm d 1,orbit_add,oddCount_add,s]
    have o : oddCount (2*(2^d*N)) 1=0 := by simp [oddCount,orbit]
    rw [o,Nat.zero_add]
    exact ih

theorem balance (M : Nat) {N : Nat} (pos : 0<N) (up : N≤orbit N N.log2) :
    0<lifted N ∧ (lifted N).log2=height N ∧
    orbit (lifted N) (height N)=orbit N N.log2 ∧
    oddCount (lifted N) (height N)=oddCount N N.log2 ∧
    Mer494.bad M (height N) (lifted N)=false := by
  let d := height N-N.log2
  have hd : d+N.log2=height N := Nat.sub_add_cancel (bounds pos up).1
  have p : 0<lifted N := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have lo := Nat.mul_le_mul_left (2^d) (Nat.log2_self_le (Nat.ne_of_gt pos))
  have hi := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=N))
    (Nat.pow_pos (by decide : 0<2) (n:=d))
  rw [← Nat.pow_add,hd] at lo
  rw [← Nat.pow_add,← Nat.add_assoc,hd] at hi
  have l := (Nat.le_log2 (Nat.ne_of_gt p)).mpr lo
  have u := (Nat.log2_lt (Nat.ne_of_gt p)).mpr hi
  obtain ⟨a,b⟩ := evenPrefix N d
  have eq : orbit (lifted N) (height N)=orbit N N.log2 := by
    rw [← hd,orbit_add,show lifted N=2^d*N from rfl,a]
  have q : oddCount (lifted N) (height N)=oddCount N N.log2 := by
    rw [← hd,oddCount_add,show lifted N=2^d*N from rfl,a,b,Nat.zero_add]
  refine ⟨p,by omega,eq,q,?_⟩
  unfold Mer494.bad Mer494.outside
  rw [q,height,show 2*oddCount N N.log2-oddCount N N.log2=oddCount N N.log2 by omega,
    Nat.add_mul,Nat.mul_left_comm M 2,Nat.mul_assoc 2 M]
  simp only [decide_eq_false_iff_not]
  omega

end Mer507
