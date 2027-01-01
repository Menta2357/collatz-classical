import FirstDeficit

namespace MCycle
open TerrasClock (orbit shortcut oddCount orbit_add oddCount_add)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 16384

theorem allOdd {x a m : Nat} (start : x+1=2^m*a) :
    ∀ n ≤ m, oddCount x n=n := by
  induction m generalizing x a with
  | zero =>
    intro n le
    rw [show n=0 by omega]
    rfl
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^m),Nat.mul_assoc] at start
    have o : x%2=1 := by omega
    have step := TerrasClock.shortcut_odd o
    have next : orbit x 1+1=2^m*(3*a) := by
      change shortcut x+1=_
      rw [Nat.mul_left_comm]
      omega
    intro n le
    cases n with
    | zero => rfl
    | succ n =>
      have one : oddCount x 1=1 := by simp [oddCount,orbit,o]
      rw [show n+1=1+n by omega,oddCount_add,one,ih next n (by omega)]

theorem hook (i : Nat) :
    orbit (16*i+11) 4=27*i+20 ∧
    oddCount (16*i+11) 1=1 ∧ oddCount (16*i+11) 2=2 ∧
    oddCount (16*i+11) 3=2 ∧ oddCount (16*i+11) 4=3 := by
  have t1 : orbit (16*i+11) 1=24*i+17 := by
    change shortcut (16*i+11)=_
    unfold shortcut; split <;> omega
  have t2 : orbit (16*i+11) 2=36*i+26 := by
    rw [orbit,t1]; unfold shortcut; split <;> omega
  have t3 : orbit (16*i+11) 3=18*i+13 := by
    rw [orbit,t2]; unfold shortcut; split <;> omega
  have t4 : orbit (16*i+11) 4=27*i+20 := by
    rw [orbit,t3]; unfold shortcut; split <;> omega
  refine ⟨t4,?_⟩
  have c1 : oddCount (16*i+11) 1=1 := by
    rw [oddCount,orbit,if_pos (by omega)]
    rfl
  have c2 : oddCount (16*i+11) 2=2 := by
    rw [oddCount,c1,t1,if_pos (by omega)]
  have c3 : oddCount (16*i+11) 3=2 := by
    rw [oddCount,c2,t2,if_neg (by omega)]
  refine ⟨c1,c2,c3,?_⟩
  rw [oddCount,c3,t3,if_pos (by omega)]

theorem longStart {i m : Nat} (entry : 9*i+7=2^m) {n : Nat} (pos : 0<n)
    (le : n≤4+m) : 2^n<3^oddCount (16*i+11) n := by
  obtain ⟨contact,t1,t2,t3,t4⟩ := hook i
  by_cases sm : n<4
  · rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
    · rw [t1]; decide
    · rw [t2]; decide
    · rw [t3]; decide
  obtain ⟨k,eq,hk⟩ : ∃ k, n=4+k ∧ k≤m := ⟨n-4,by omega,by omega⟩
  have start : (27*i+20)+1=2^m*3 := by omega
  rw [eq,oddCount_add,t4,contact,allOdd start _ hk,Nat.pow_add,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2^4<3^3)
    (Nat.pow_pos (by decide : 0<2))) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 2≤3) k))

/-- The arithmetic window, real component and any fixed prefix can all
    hold without a proof of minimum or of an infinite escape. -/
theorem arbitraryWindow (cut : Nat) :
    ∃ i m b, 1024≤m ∧ cut≤m ∧ m%6=4 ∧ 9*i+7=2^m ∧
      B≤b ∧ 16*i<9*(b+1) ∧ b≤16*i+11 ∧ survive b ∧
      orbit b 4=27*i+20 ∧ ∀ n : Nat, 0<n → n≤cut → 2^n<3^oddCount b n := by
  have residue : ∀ k : Nat, 2^(4+18*k)%27=16 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_add _ (4+18*k),Nat.mul_mod,ih]
  let m := 4+18*(cut+1024)
  have high : 1024≤m := by unfold m; omega
  have ge : cut≤m := by unfold m; omega
  have big : (2:Nat)^1024 ≤ 2^m := Nat.pow_le_pow_right (by decide) high
  have eqB : (2:Nat)^1024=8*B := by decide +kernel
  have rem : 2^m%27=16 := residue _
  obtain ⟨w,eq⟩ : ∃ w, 2^m=27*w+16 := ⟨2^m/27,by omega⟩
  let i := 3*w+1
  have entry : 9*i+7=2^m := by unfold i; omega
  refine ⟨i,m,16*i+11,high,ge,by unfold m; omega,entry,by omega,by omega,
    Nat.le_refl _,?_,(hook i).1,fun n pos hl => longStart entry pos (by omega)⟩
  unfold i survive
  rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with h|h|h <;> omega
end MCycle
