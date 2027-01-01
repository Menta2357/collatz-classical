import ShadowOrientedNegativeAllTailsV2
namespace ShadowOrientedNegativeSeed
open ShadowOrientedNegativeAllTailsV2 ShadowOrientedNegativePrefix ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000

def walk (n : Nat) : Nat → Nat × Nat
  | 0 => (n,0)
  | k+1 => let p := walk n k
           (minusStep p.1,p.2+(if p.1%2=1 then 1 else 0))

theorem walk_correct (n k : Nat) : walk n k=(minusOrbit n k,minusOdd n k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [walk,ih,minusOrbit,minusOdd]

structure Row where
  r : Nat
  kx : Nat
  ky : Nat
  H : Nat

def check (s : Row) : Bool :=
  let px := walk (3*s.r-2) s.kx
  let py := walk (27*s.r-20) s.ky
  decide (0<s.r ∧ s.kx≤s.H ∧ s.ky≤s.H ∧ s.r≤2^s.H ∧ px.1=1 ∧ py.1=1 ∧
    3≤1+px.2 ∧ 40*max (2^(s.H-s.kx)*3^(1+px.2)) (2^(s.H-s.ky)*3^(3+py.2))≤9*(2^s.H-s.r))

theorem sound (s : Row) (ok : check s=true) {h c : Nat} (hh : s.H≤h) (cp : 0<c)
    (rev : Bool) : ¬WMin (2^h*c-s.r) rev := by
  unfold check at ok
  simp only [decide_eq_true_eq,walk_correct,Prod.fst,Prod.snd] at ok
  rcases ok with ⟨rp,hx,hy,rh,px,py,ex3,bound⟩
  exact uniform rp hx hy rh px py ex3 bound hh cp rev

end ShadowOrientedNegativeSeed
