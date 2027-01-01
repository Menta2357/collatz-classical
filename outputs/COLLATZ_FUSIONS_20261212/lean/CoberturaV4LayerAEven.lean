import CoberturaV4Kernel

namespace CollatzCharacterBridge.CoberturaV4LayerAEven

open TerrasClock (orbit oddCount)
open CoberturaV4Kernel (X Y C IH Region)
open CoberturaInverted (cylinder converges_shift)

set_option maxHeartbeats 850000

private theorem lifted {x base n q target odds : Nat}
    (start : x=base+2^n*q) (hit : orbit base n=target) (count : oddCount base n=odds) :
    orbit x n=target+3^odds*q := by
  rw [start,(cylinder base n q).1,hit,count]

private theorem at_same_terminal {x y k l : Nat}
    (hits : orbit x k=orbit y l) (hy : C y) : C x :=
  (converges_shift x k).mp (hits.symm ▸ (converges_shift y l).mpr hy)

private theorem strip_four (n : Nat) : C (486*n+1) → C (648*n+1) := by
  intro h
  apply (converges_shift (648*n+1) 2).mp
  have hit := lifted (x:=648*n+1) (base:=1) (n:=2) (q:=162*n) (target:=1) (odds:=1)
    (by omega) (by decide) (by decide)
  have endpoint : orbit (648*n+1) 2=486*n+1 := by
    rw [hit]; omega
  rwa [endpoint]

private theorem before_odd (n : Nat) : C (81+162*n) → C (325+648*n) := by
  apply at_same_terminal (k:=3) (l:=1)
  have left := lifted (x:=325+648*n) (base:=325) (n:=3) (q:=81*n) (target:=122) (odds:=1)
    (by omega) (by decide) (by decide)
  have right := lifted (x:=81+162*n) (base:=81) (n:=1) (q:=81*n) (target:=122) (odds:=1)
    (by omega) (by decide) (by decide)
  rw [left,right]

private theorem odd_one (n : Nat) : C (163+1296*n) → C (81+648*n) := by
  apply at_same_terminal (k:=3) (l:=4)
  have left := lifted (x:=81+648*n) (base:=81) (n:=3) (q:=81*n) (target:=92) (odds:=2)
    (by omega) (by decide) (by decide)
  have right := lifted (x:=163+1296*n) (base:=163) (n:=4) (q:=81*n) (target:=92) (odds:=2)
    (by omega) (by decide) (by decide)
  rw [left,right]

private theorem odd_three {v : Nat} (ih : IH v) (n : Nat) (price : 324+432*n<v) :
    C (487+648*n) → C (243+324*n) := by
  intro smaller
  let t := 324+432*n
  have xEq : X t=974+1296*n := by
    change 3*(324+432*n)+2=974+1296*n
    omega
  have yEq : Y t=8768+11664*n := by
    change 27*(324+432*n)+20=8768+11664*n
    omega
  have xhit := lifted (x:=X t) (base:=974) (n:=1) (q:=648*n) (target:=487) (odds:=0)
    (by rw [xEq]; omega) (by decide) (by decide)
  have hx : C (X t) := (converges_shift (X t) 1).mp (by rwa [xhit,Nat.pow_zero,Nat.one_mul])
  have hy : C (Y t) := ih t price hx
  apply at_same_terminal (k:=2) (l:=4) (y:=Y t) _ hy
  have left := lifted (x:=243+324*n) (base:=243) (n:=2) (q:=81*n) (target:=548) (odds:=2)
    (by omega) (by decide) (by decide)
  have right := lifted (x:=Y t) (base:=8768) (n:=4) (q:=729*n) (target:=548) (odds:=0)
    (by rw [yEq]; omega) (by decide) (by decide)
  rw [left,right]
  omega

private theorem odd_five {v : Nat} (ih : IH v) (region : Region v) (n : Nat)
    (price : 3+6*n<v) (bound : 171*(12+18*n)<v) : C (405+648*n) := by
  let t := 3+6*n
  have xEq : X t=11+18*n := by
    change 3*(3+6*n)+2=11+18*n
    omega
  have yEq : Y t=101+162*n := by
    change 27*(3+6*n)+20=101+162*n
    omega
  have hx : C (X t) := by
    rw [xEq]
    exact region _ (by omega) (by omega)
  have hy : C (Y t) := ih t price hx
  apply at_same_terminal (k:=3) (l:=1) (y:=Y t) _ hy
  have left := lifted (x:=405+648*n) (base:=405) (n:=3) (q:=81*n) (target:=152) (odds:=1)
    (by omega) (by decide) (by decide)
  have right := lifted (x:=Y t) (base:=101) (n:=1) (q:=81*n) (target:=152) (odds:=1)
    (by rw [yEq]; omega) (by decide) (by decide)
  rw [left,right]

/-- The even part of layer A. The parameter falls while carrying the same
transfer and regional obligations. The odd part can be supplied separately. -/
theorem layerA {v : Nat} (ih : IH v) (region : Region v)
    (odd : ∀ z, 0<z → 81∣z → z%2=1 → IH (256*(z/27)+4) → Region (256*(z/27)+4) → C (2*z+1))
    (z : Nat) (pos : 0<z) (multiple : 81∣z) (bound : 256*(z/27)+4≤v) : C (2*z+1) := by
  obtain ⟨n,rfl⟩ := multiple
  have reduce (k : Nat) : 0<k → 768*k+4≤v → C (162*k+1) := by
    induction k using Nat.strongRecOn with
    | ind k smaller =>
      intro positive limit
      by_cases kOdd : k%2=1
      · have out := odd (81*k) (by omega) ⟨k,rfl⟩ (by omega)
          (fun t ht => ih t (by omega)) (fun s hp hs => region s hp (by omega))
        simpa only [show ∀ x : Nat, 2*(81*x)=162*x by intro x; omega] using out
      by_cases four : k%4=0
      · let a := k/4
        have form : k=4*a := by dsimp [a]; omega
        have rest := smaller (3*a) (by omega) (by omega) (by omega)
        rw [show 162*(3*a)+1=486*a+1 by omega] at rest
        rw [show 162*k+1=648*a+1 by omega]
        exact strip_four a rest
      let a := k/4
      let r := 2*a+1
      have form : k=2*r := by dsimp [a,r]; omega
      have positiveR : 0<r := by dsimp [r]; omega
      have oddR : r%2=1 := by dsimp [r]; omega
      have atU : C (81*r) := by
        by_cases first : r%8=1
        · let h := r/8
          have rEq : r=1+8*h := by dsimp [h]; omega
          have rest := smaller r (by omega) positiveR (by omega)
          rw [show 162*r+1=163+1296*h by omega] at rest
          rw [show 81*r=81+648*h by omega]
          exact odd_one h rest
        by_cases second : r%4=3
        · let h := r/4
          have rEq : r=3+4*h := by dsimp [h]; omega
          have rest := smaller r (by omega) positiveR (by omega)
          rw [show 162*r+1=487+648*h by omega] at rest
          rw [show 81*r=243+324*h by omega]
          exact odd_three ih h (by omega) rest
        let h := r/8
        have rEq : r=5+8*h := by dsimp [h]; omega
        rw [show 81*r=405+648*h by omega]
        exact odd_five ih region h (by omega) (by omega)
      have uEq : 81*r=81+162*a := by dsimp [r]; omega
      rw [uEq] at atU
      rw [show 162*k+1=325+648*a by omega]
      exact before_odd a atU
  have done := reduce n (by omega) (by omega)
  simpa only [show ∀ x : Nat, 2*(81*x)=162*x by intro x; omega] using done

end CollatzCharacterBridge.CoberturaV4LayerAEven
