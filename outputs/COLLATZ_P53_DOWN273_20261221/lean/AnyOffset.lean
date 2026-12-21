import NormalizedBridge
namespace AnyOffset
open GapSelector (F run)
open NormalizedBridge (pickExact run_even)
theorem minusOffset (K C b d : Nat) (cp : 0<C) (odd : d%2=1) :
    ∃ t h, ∀ z, let s := b+d*(t+2^h*z)
      run h (3^K*s-C)=run h s := by
  obtain ⟨j,g,_,hr0,ho0⟩ := RationalEntry.entry K C cp
  have cut (s v : Nat) (h : 3^K*s=C+2^j*v) : run j s=g+v := by
    have e := RationalLift.lift (3^K) (RationalEntry.powOdd K) j C s v h
    rw [hr0,ho0,← Nat.mul_add] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
  let D : Nat := 3^K
  have do' : D%2=1 := RationalEntry.powOdd K
  have hOdd : (D*d)%2=1 := by rw [Nat.mul_mod,do',odd]
  obtain ⟨t0,v,ht⟩ := pickExact j (D*b) (D*d) C hOdd
  obtain ⟨w,k,meet⟩ := GapSelector.selector g v (D*d) hOdd
  refine ⟨t0+2^j*w,j+k,?_⟩
  intro z
  dsimp only
  let y := w+2^k*z
  let x := b+d*(t0+2^j*y)
  have he : b+d*(t0+2^j*w+2^(j+k)*z)=x := by
    unfold x y
    rw [Nat.pow_add]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he]
  have hx : D*x=C+2^j*(v+(D*d)*y) := by
    unfold x
    calc
      D*(b+d*(t0+2^j*y))=(D*b+D*d*t0)+2^j*(D*d*y) := by
        simp only [Nat.mul_add]; ac_rfl
      _ = _ := by rw [ht]; simp only [Nat.mul_add,Nat.add_assoc]
  have hl : D*x-C=2^j*(v+(D*d)*y) := by omega
  have hr := cut x (v+(D*d)*y) hx
  change run (j+k) (D*x-C)=run (j+k) x
  rw [GapSelector.run_add,GapSelector.run_add,hl,run_even,hr,Nat.add_comm g]
  exact meet z


#print axioms minusOffset
end AnyOffset
