import RationalLift
namespace NormalizedBridge
open GapSelector (F run)

private theorem parityChoice (b d r : Nat) (hd : d%2=1) :
    ∃ e, (b+d*e)%2=r%2 := by
  by_cases hb : b%2=r%2
  · exact ⟨0,by simpa using hb⟩
  · refine ⟨1,?_⟩
    simp only [Nat.mul_one]
    rw [Nat.add_mod,hd]
    omega

theorem pickExact (k b d r : Nat) (hd : d%2=1) :
    ∃ t v, b+d*t=r+2^k*v := by
  induction k generalizing b r with
  | zero =>
    have h : r≤b+d*r := by
      have hh : 1≤d := by omega
      have hM := Nat.mul_le_mul_right r hh
      simp only [Nat.one_mul] at hM
      omega
    exact ⟨r,b+d*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := parityChoice b d r hd
    obtain ⟨u,v,hu⟩ := ih ((b+d*e)/2) (r/2)
    refine ⟨e+2*u,v,?_⟩
    calc
      b+d*(e+2*u) = (b+d*e)+2*(d*u) := by rw [Nat.mul_add]; ac_rfl
      _ = r%2+2*((b+d*e)/2+d*u) := by
        have h0 := Nat.mod_add_div (b+d*e) 2
        rw [he] at h0
        rw [Nat.mul_add,← Nat.add_assoc,h0]
      _ = r+2^(k+1)*v := by
        rw [hu,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div,Nat.pow_succ]
        ac_rfl

theorem run_even (j v : Nat) : run j (2^j*v)=v := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have e : 2^(j+1)*v=2*(2^j*v) := by rw [Nat.pow_succ]; ac_rfl
    have H (w : Nat) : F (2*w)=w := by
      unfold F
      have he : 2*w%2=0 := by omega
      rw [if_pos he]
      omega
    rw [e,run,H]
    exact ih

theorem normalized (K b d : Nat) (odd : d%2=1) :
    ∃ t h, ∀ z, let s := b+d*(t+2^h*z)
      run h (3^K*s-1)=run h s := by
  obtain ⟨j,g,_,cut⟩ := RationalLift.equalSlopeCut K
  let D : Nat := 3^K
  have do' : D%2=1 := RationalEntry.powOdd K
  have hOdd : (D*d)%2=1 := by rw [Nat.mul_mod,do',odd]
  obtain ⟨t0,v,ht⟩ := pickExact j (D*b) (D*d) 1 hOdd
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
  have hx : D*x=1+2^j*(v+(D*d)*y) := by
    unfold x
    calc
      D*(b+d*(t0+2^j*y))=(D*b+D*d*t0)+2^j*(D*d*y) := by
        simp only [Nat.mul_add]; ac_rfl
      _ = _ := by rw [ht]; simp only [Nat.mul_add,Nat.add_assoc]
  have hl : D*x-1=2^j*(v+(D*d)*y) := by omega
  have hr := cut x (v+(D*d)*y) hx
  change run (j+k) (D*x-1)=run (j+k) x
  rw [GapSelector.run_add,GapSelector.run_add,hl,run_even,hr,Nat.add_comm g]
  exact meet z

#print axioms pickExact
#print axioms normalized
end NormalizedBridge
