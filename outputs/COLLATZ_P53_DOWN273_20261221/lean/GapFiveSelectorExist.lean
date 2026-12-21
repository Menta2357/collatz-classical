import DyadicSelector

namespace GapFiveSelectorExist

private theorem odd9 (h : Nat) : (9:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp

/-- Selection of an entire dyadic subprogression, not a bounded clock search.
    Rho and l specify the eventual exit. -/
theorem every (A B k l rho : Nat) (odd : B%2=1) (hl : 0<l)
    (hr : 0<rho) (bound : rho<2^l) (even : rho%2=0) :
    ∃ r : Nat, r<2^(3*k+l) ∧ ∀ z : Nat, ∃ d v : Nat,
      2≤d ∧ 512*(A+B*(r+2^(3*k+l)*z))=8^(k+3)*d ∧
      9^(k+3)*d=rho+2^l*v := by
  let M := (2:Nat)^l
  let H := k+3
  let P := (8:Nat)^k
  obtain ⟨alpha,halpha,ha⟩ := DyadicSelector.existsAffine 0 (9^H) rho l (odd9 H)
  have he : (9^H*alpha)%M=rho := by
    rw [Nat.mod_eq_of_lt bound] at ha
    simpa [M] using ha
  have twoM : 2 ∣ M := by
    unfold M
    obtain ⟨s,hs⟩ : ∃ s : Nat, l=s+1 := ⟨l-1,by omega⟩
    rw [hs,Nat.pow_succ]
    exact ⟨2^s,Nat.mul_comm _ _⟩
  have ae : alpha%2=0 := by
    have ee := congrArg (fun x : Nat => x%2) he
    change (9^H*alpha%M)%2=rho%2 at ee
    rw [Nat.mod_mod_of_dvd _ twoM,Nat.mul_mod,odd9,Nat.one_mul,Nat.mod_mod,even] at ee
    exact ee
  have alpha2 : 2≤alpha := by
    by_cases hz : alpha=0
    · subst alpha; simp at he; omega
    · omega
  have fac : (2:Nat)^(3*k+l)=P*M := by
    unfold P M
    rw [Nat.pow_add, Nat.pow_mul]
  obtain ⟨r,rr,hh⟩ := DyadicSelector.existsAffine A B (P*alpha) (3*k+l) odd
  refine ⟨r,rr,?_⟩
  intro z
  let T := r+2^(3*k+l)*z
  let C := A+B*T
  have hh2 : C%(P*M)=P*alpha := by
    have hh3 : (A+B*r)%(P*M)=P*alpha := by
      rw [fac,Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left halpha (Nat.pow_pos (by decide)))] at hh
      exact hh
    unfold C T
    rw [Nat.mul_add,←Nat.add_assoc,fac]
    rw [show B*(P*M*z)=(P*M)*(B*z) by ac_rfl,Nat.add_mul_mod_self_left]
    exact hh3
  let d := alpha+M*(C/(P*M))
  have Cval : C=P*d := by
    have q := Nat.mod_add_div C (P*M)
    rw [hh2] at q
    unfold d
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact q.symm
  have e9 : (9^H*d)%M=rho := by
    unfold d
    rw [Nat.mul_add,show 9^H*(M*(C/(P*M)))=M*(9^H*(C/(P*M))) by ac_rfl,Nat.add_mul_mod_self_left]
    exact he
  refine ⟨d,9^H*d/M,(Nat.le_trans alpha2 (Nat.le_add_right _ _)),?_,?_⟩
  · change 512*C=8^(k+3)*d
    rw [Cval,Nat.pow_add]
    change 512*(8^k*d)=(8^k*512)*d
    ac_rfl
  · have eq := Nat.mod_add_div (9^H*d) M
    rw [e9] at eq
    exact eq.symm

#print axioms every
end GapFiveSelectorExist
