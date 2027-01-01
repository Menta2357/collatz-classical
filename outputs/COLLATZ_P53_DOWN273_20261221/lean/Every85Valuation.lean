import Phase85Physical
namespace Every85Valuation
open GapSelector (F run run_add)
open NormalizedBridge (pickExact)
open Phase85Physical (X Y W)
theorem oddM (k : Nat) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^(9+2*k)*s) ∧ run (20+H) (X q)=run (20+H) (Y q) := by
  let m := 9+2*k
  obtain ⟨q0,v,hv0⟩ := pickExact (m+1) 129140558 129140163 (2^m) (by decide)
  have hv : W q0=2^m+2^(m+1)*v := hv0
  obtain ⟨t,h,lift⟩ := PlusOffset.plusOne k v 129140163 (by decide)
  refine ⟨q0+2^(m+1)*t,(m+1)+h,?_⟩
  intro z
  dsimp only
  let q := q0+2^(m+1)*t+2^(m+1+h)*z
  let s := 2*(v+129140163*(t+2^h*z))+1
  have hw : W q=2^m*s := by
    unfold q W s
    rw [Nat.pow_add 2 (m+1) h]
    have hq : q0+2^(m+1)*t+2^(m+1)*2^h*z=q0+2^(m+1)*(t+2^h*z) := by
      simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [hq]
    simp only [Nat.mul_add,← Nat.add_assoc]
    have hv' : 129140558+129140163*q0=2^m+2^(m+1)*v := hv
    rw [hv']
    simp only [Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    ac_rfl
  change (∃ s, s%2=1 ∧ W q=2^m*s) ∧ run (20+(m+1+h)) (X q)=run (20+(m+1+h)) (Y q)
  refine ⟨⟨s,by unfold s; omega,hw⟩,?_⟩
  obtain ⟨hx,hy⟩ := Phase85Physical.cutEven k q s hw
  change run (20+m) (X q)=_ at hx
  change run (20+m) (Y q)=_ at hy
  have clock : 20+(m+1+h)=(20+m)+(h+1) := by omega
  rw [clock,run_add (20+m) (h+1) (X q),run_add (20+m) (h+1) (Y q),hx,hy]
  exact lift z

theorem evenM (k : Nat) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^(8+2*k)*s) ∧ run (20+H) (X q)=run (20+H) (Y q) := by
  let m := 8+2*k
  obtain ⟨q0,v,hv0⟩ := pickExact (m+1) 129140558 129140163 (2^m) (by decide)
  have hv : W q0=2^m+2^(m+1)*v := hv0
  obtain ⟨t,h,lift⟩ := PlusOffset.plusTwo k v 129140163 (by decide)
  refine ⟨q0+2^(m+1)*t,(m+1)+h,?_⟩
  intro z
  dsimp only
  let q := q0+2^(m+1)*t+2^(m+1+h)*z
  let s := 2*(v+129140163*(t+2^h*z))+1
  have hw : W q=2^m*s := by
    unfold q W s
    rw [Nat.pow_add 2 (m+1) h]
    have hq : q0+2^(m+1)*t+2^(m+1)*2^h*z=q0+2^(m+1)*(t+2^h*z) := by
      simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [hq]
    simp only [Nat.mul_add,← Nat.add_assoc]
    have hv' : 129140558+129140163*q0=2^m+2^(m+1)*v := hv
    rw [hv']
    simp only [Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    ac_rfl
  change (∃ s, s%2=1 ∧ W q=2^m*s) ∧ run (20+(m+1+h)) (X q)=run (20+(m+1+h)) (Y q)
  refine ⟨⟨s,by unfold s; omega,hw⟩,?_⟩
  obtain ⟨hx,hy⟩ := Phase85Physical.cutOdd k q s hw
  change run (20+m) (X q)=_ at hx
  change run (20+m) (Y q)=_ at hy
  have clock : 20+(m+1+h)=(20+m)+(h+1) := by omega
  rw [clock,run_add (20+m) (h+1) (X q),run_add (20+m) (h+1) (Y q),hx,hy]
  exact lift z

theorem every (m : Nat) (hm : 8≤m) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^m*s) ∧ run (20+H) (X q)=run (20+H) (Y q) := by
  by_cases e : m%2=0
  · have eq : 8+2*((m-8)/2)=m := by omega
    simpa only [eq] using evenM ((m-8)/2)
  · have eq : 9+2*((m-9)/2)=m := by omega
    simpa only [eq] using oddM ((m-9)/2)

#print axioms every
end Every85Valuation
