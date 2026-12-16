import CoberturaV4Kernel

namespace CollatzCharacterBridge.NexoRegionOddRun

open CoberturaV4Kernel (C IH X Y Transfer)
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)

set_option maxHeartbeats 850000

private theorem factor (x : Nat) (positive : 0<x) :
    ∃ a m : Nat, m%2=1 ∧ x=2^a*m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2=1
    · exact ⟨0,x,odd,by simp⟩
    · have hp : 0<x/2 := by omega
      obtain ⟨a,m,mo,eq⟩ := ih (x/2) (by omega) hp
      refine ⟨a+1,m,mo,?_⟩
      have twice : x=2*(x/2) := by omega
      calc
        x=2*(x/2) := twice
        _=2*(2^a*m) := by rw [eq]
        _=2^(a+1)*m := by rw [Nat.pow_succ]; ac_rfl

/-- The clock follows the physical odd run from the specified origin. -/
theorem oddRun_endpoint {x a m : Nat} (entry : x+1=2^a*m) :
    orbit x a+1=3^a*m := by
  induction a generalizing x m with
  | zero => simpa [orbit] using entry
  | succ a ih =>
    have input : x+1=2*(2^a*m) := by
      calc
        _=2^(a+1)*m := entry
        _=2*(2^a*m) := by rw [Nat.pow_succ]; ac_rfl
    have first := shortcut_odd (x:=x) (by omega)
    have next : shortcut x+1=2^a*(3*m) := by
      rw [show 2^a*(3*m)=3*(2^a*m) by ac_rfl]
      omega
    rw [show a+1=1+a by omega,orbit_add]
    change orbit (shortcut x) a+1=3^(1+a)*m
    rw [Nat.add_comm 1 a,Nat.pow_succ,Nat.mul_assoc]
    exact ih next

private theorem oddTimesPower (a m : Nat) (odd : m%2=1) :
    (3^a*m)%2=1 := by
  induction a with
  | zero => simpa using odd
  | succ a ih =>
    rw [Nat.pow_succ,show 3^a*3*m=3*(3^a*m) by ac_rfl]
    omega

private theorem evenEven {x : Nat} (phase : x%4=0) :
    4*orbit x 2=x := by
  have first := shortcut_even (x:=x) (by omega)
  have last := shortcut_even (x:=shortcut x) (by omega)
  change 4*shortcut (shortcut x)=x
  omega

private theorem evenOdd {x : Nat} (phase : x%4=2) :
    4*orbit x 2=3*x+2 := by
  have first := shortcut_even (x:=x) (by omega)
  have last := shortcut_odd (x:=shortcut x) (by omega)
  change 4*shortcut (shortcut x)=3*x+2
  omega

private theorem ratio {a : Nat} (short : a≤21) : 3^a<6156*2^a := by
  have split : a+(21-a)=21 := by omega
  have compare : (2:Nat)^(21-a)≤3^(21-a) := Nat.pow_le_pow_left (by decide) _
  have price : 3^a*2^(21-a)<(6156*2^a)*2^(21-a) := calc
    _ ≤ 3^a*3^(21-a) := Nat.mul_le_mul_left _ compare
    _ = 3^21 := by rw [←Nat.pow_add,split]
    _ < 6156*2^21 := by decide
    _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add,split]
  exact Nat.lt_of_mul_lt_mul_right price

private theorem paid_short {v n r m : Nat} (ih : IH v) (phase : n%4=3)
    (bound : 171*(n+1)≤v) (previous : C (n-1)) (factorization : n+1=2^(r+1)*m)
    (odd : m%2=1) (short : r+1≤21) : C n := by
  let U := 3^r*m
  let A := orbit n (r+1)
  let P := orbit (n-1) (r+1)
  have input : n+1=2*(2^r*m) := by rw [factorization,Nat.pow_succ]; ac_rfl
  have rPositive : 0<r := by
    by_cases rz : r=0
    · rw [rz] at input
      simp only [Nat.pow_zero,Nat.one_mul] at input
      omega
    · omega
  have prevEven := shortcut_even (x:=n-1) (by omega)
  have prevInput : shortcut (n-1)+1=2^r*m := by omega
  have pBook : P+1=U := by
    dsimp only [P,U]
    rw [show r+1=1+r by omega,orbit_add]
    exact oddRun_endpoint prevInput
  have aBook : A+1=3*U := by
    have e := oddRun_endpoint factorization
    change A+1=3^(r+1)*m at e
    rw [Nat.pow_succ,show 3^r*3*m=3*(3^r*m) by ac_rfl] at e
    exact e
  have uOdd : U%2=1 := oddTimesPower r m odd
  have prevConv : C P := (CoberturaInverted.converges_shift (n-1) (r+1)).mpr previous
  apply (CoberturaInverted.converges_shift n (r+1)).mp
  apply (CoberturaInverted.converges_shift A 2).mp
  have fromPrev : C (orbit P 2) := (CoberturaInverted.converges_shift P 2).mpr prevConv
  by_cases merge : U%4=3
  · have left := evenEven (x:=A) (by omega)
    have right := evenOdd (x:=P) (by omega)
    have eq : orbit A 2=orbit P 2 := by omega
    rw [eq]
    exact fromPrev
  have left := evenOdd (x:=A) (by omega)
  have right := evenEven (x:=P) (by omega)
  have uMod : U%3=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    dsimp only [U]
    rw [hk,Nat.pow_succ,show 3^k*3*m=3*(3^k*m) by ac_rfl]
    omega
  let t := orbit P 2/3
  have hx : orbit P 2=X t := by dsimp only [t,X,CoberturaInverted.X]; omega
  have hy : orbit A 2=Y t := by dsimp only [Y,CoberturaInverted.Y] at *; omega
  have request : 36*t+27=3*U := by
    rw [hx] at right
    dsimp only [X,CoberturaInverted.X] at right
    omega
  have power : 3*U=3^(r+1)*m := by dsimp only [U]; rw [Nat.pow_succ]; ac_rfl
  have size := Nat.mul_le_mul_right m (Nat.le_of_lt (ratio short))
  rw [power] at request
  rw [Nat.mul_assoc,←factorization] at size
  have scaled := Nat.mul_le_mul_left 36 bound
  have price : t<v := by omega
  rw [hx] at fromPrev
  rw [hy]
  exact ih t price fromPrev

/-- The odd-run proof covers every case except the explicit high
valuation of n+1. The transfer hypothesis remains an argument. -/
theorem converges_or_very_large_div {v n : Nat} (ih : IH v)
    (oddRun : n%4=3) (bound : 171*(n+1)≤v) (previous : C (n-1)) :
    C n ∨ 4194304 ∣ n+1 := by
  obtain ⟨a,m,mo,eq⟩ := factor (n+1) (by omega)
  by_cases short : a≤21
  · cases a with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at eq
      omega
    | succ r =>
      exact Or.inl (paid_short ih oddRun bound previous eq mo short)
  · have ample : 22≤a := by omega
    have split : 2^a=2^22*2^(a-22) := by rw [←Nat.pow_add,Nat.add_sub_of_le ample]
    refine Or.inr ⟨2^(a-22)*m,?_⟩
    rw [eq,split,Nat.mul_assoc]

theorem converges_or_large_div {v n : Nat} (ih : IH v) (oddRun : n%4=3)
    (bound : 171*(n+1)≤v) (previous : C (n-1)) : C n ∨ 8192 ∣ n+1 := by
  rcases converges_or_very_large_div ih oddRun bound previous with yes | divisible
  · exact Or.inl yes
  exact Or.inr (Nat.dvd_trans (by decide : 8192 ∣ 4194304) divisible)

end CollatzCharacterBridge.NexoRegionOddRun
