import AnyOffset
namespace GapFifteenCycle
open GapSelector
set_option maxHeartbeats 150000000

private theorem three (n : Nat) (hn : 2≤n) :
    run 3 (8*n-10)=9*n-10 := by
  have t0 : F (8*n-10)=4*n-5 := by
    unfold F; rw [if_pos (by omega)]; omega
  have t1 : F (4*n-5)=6*n-7 := by
    unfold F; rw [if_neg (by omega)]; omega
  have t2 : F (6*n-7)=9*n-10 := by
    unfold F; rw [if_neg (by omega)]; omega
  change F (F (F (8*n-10)))=9*n-10
  rw [t0,t1,t2]

theorem right (k D s : Nat) (hd : 2≤D) (hs : 0<s) :
    run (3*k) (D*(8^k*s)-10)=9^k*D*s-10 := by
  induction k generalizing D with
  | zero => simp [run]
  | succ k ih =>
    have H : 2≤D*(8^k*s) :=
      calc
        2 ≤ D*1 := by simpa
        _ ≤ D*(8^k*s) := Nat.mul_le_mul_left D (Nat.mul_pos (Nat.pow_pos (by decide)) hs)
    rw [show 3*(k+1)=3+3*k by omega,run_add]
    rw [show D*(8^(k+1)*s)=8*(D*(8^k*s)) by simp only [Nat.pow_succ]; ac_rfl, three _ H]
    rw [show 9*(D*(8^k*s))=(9*D)*(8^k*s) by rw [Nat.mul_assoc], ih (9*D) (by omega)]
    simp only [Nat.pow_succ]
    ac_rfl

theorem left (k s : Nat) : run (3*k) (8^k*s)=s := by
  have e : 8^k=2^(3*k) := by rw [Nat.pow_mul]
  rw [e,NormalizedBridge.run_even]

theorem anyHeight (k b d : Nat) (hb : 0<b) (hd : d%2=1) :
    ∃ t h, ∀ z, let s := b+d*(t+2^h*z)
      run (3*k+h) (9*(8^k*s)-10)=run (3*k+h) (8^k*s) := by
  obtain ⟨t,h,hh⟩ := AnyOffset.minusOffset (2*k+2) 10 b d (by decide) hd
  refine ⟨t,h,?_⟩
  intro z
  dsimp only
  let s := b+d*(t+2^h*z)
  have hs : 0<s := by unfold s; omega
  change run (3*k+h) (9*(8^k*s)-10)=run (3*k+h) (8^k*s)
  rw [run_add,run_add,right k 9 s (by decide) hs,left]
  have e : 9^k*9*s=3^(2*k+2)*s := by
    rw [Nat.pow_add,Nat.pow_mul]
  rw [e]
  exact hh z


theorem select (k b d : Nat) (hd : d%2=1) :
    ∃ t h, ∀ z, let q := b+d*(t+2^h*z)
      (121+729*q)%8^k=0 ∧
        run h (1079+6561*q)=run h (121+729*q) := by
  have odd : (729*d)%2=1 := by rw [Nat.mul_mod,hd]
  obtain ⟨t0,v,hv⟩ := NormalizedBridge.pickExact (3*k) (121+729*b) (729*d) 0 odd
  rw [Nat.zero_add] at hv
  have powE : 8^k=2^(3*k) := by rw [Nat.pow_mul]
  have hvp : 0<v := by
    by_cases h : v=0
    · simp [h] at hv
    · omega
  obtain ⟨t1,h,H⟩ := anyHeight k v (729*d) hvp odd
  refine ⟨t0+8^k*t1,3*k+h,?_⟩
  intro z
  dsimp only
  let q := b+d*(t0+8^k*t1+2^(3*k+h)*z)
  let x := 121+729*q
  let ss := v+729*d*(t1+2^h*z)
  have ex : x=8^k*ss := by
    unfold x q ss
    rw [Nat.pow_add,← powE]
    calc
      121+729*(b+d*(t0+8^k*t1+8^k*2^h*z))
          = ((121+729*b)+729*d*t0)+8^k*(729*d*(t1+2^h*z)) := by
            simp only [Nat.mul_add,Nat.mul_assoc]
            ac_rfl
      _ = _ := by rw [hv,← powE]; simp only [Nat.mul_add]
  have ey : 1079+6561*q=9*x-10 := by unfold x; omega
  change x%8^k=0 ∧ run (3*k+h) (1079+6561*q)=run (3*k+h) x
  rw [ey,ex]
  refine ⟨Nat.mul_mod_right _ _,?_⟩
  exact H z

#print axioms select
#print axioms anyHeight
end GapFifteenCycle
