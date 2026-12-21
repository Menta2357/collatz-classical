import Phase1107Physical
namespace Every1107Valuation
open GapSelector (F run run_add)
open NormalizedBridge (pickExact)
open Phase1107Physical (a X Y W cut)

theorem every (r : Nat) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^(5+r)*s) ∧ run (14+H) (X q)=run (14+H) (Y q) := by
  let m := 5+r
  obtain ⟨q0,v,hv0⟩ := pickExact m 445 19683 0 (by decide)
  have hv : W q0=2^m*v := by unfold W; simpa using hv0
  obtain ⟨t,h,lift⟩ := NormalizedOdd.normalizedOdd (3+r) v 19683 (by omega) (by decide)
  refine ⟨q0+2^m*t,m+h,?_⟩
  intro z
  dsimp only
  let q := q0+2^m*t+2^(m+h)*z
  let s := v+19683*(t+2^h*z)
  obtain ⟨so,matchEnd⟩ := lift z
  have hw : W q=2^m*s := by
    unfold q W s
    rw [Nat.pow_add 2 m h]
    have hq : q0+2^m*t+2^m*2^h*z=q0+2^m*(t+2^h*z) := by
      simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [hq]
    simp only [Nat.mul_add,← Nat.add_assoc]
    have hv' : 445+19683*q0=2^m*v := hv
    rw [hv']
    try simp only [Nat.mul_add]
    ac_rfl
  change (∃ s, s%2=1 ∧ W q=2^m*s) ∧ run (14+(m+h)) (X q)=run (14+(m+h)) (Y q)
  refine ⟨⟨s,so,hw⟩,?_⟩
  obtain ⟨kx,ky⟩ := cut r q s (show 0<s by change s%2=1 at so; omega) hw
  change run (14+m) (X q)=3^(3+r)*s-1 at kx
  change run (14+m) (Y q)=s at ky
  rw [← Nat.add_assoc,run_add (14+m) h (X q),run_add (14+m) h (Y q),kx,ky]
  exact matchEnd

theorem forValuation (m : Nat) (hm : 5≤m) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^m*s) ∧ run (14+H) (X q)=run (14+H) (Y q) := by
  have e : 5+(m-5)=m := by omega
  simpa only [e] using every (m-5)

#print axioms forValuation
end Every1107Valuation
