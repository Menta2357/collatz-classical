import DyadicSelector

namespace GapTripleSelector

private theorem odd3 (h : Nat) : (3:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp

/-- Selection of an entire dyadic subprogression, not a bounded clock search.
    Rho and l specify the eventual exit. -/
theorem every (A B k l rho : Nat) (odd : B%2=1) (hl : 0<l)
    (_hr : 0<rho) (bound : rho<2^l) (oddExit : rho%2=1) :
    ∃ r : Nat, r<2^(k+l) ∧ ∀ z : Nat, ∃ d v : Nat,
      0<d ∧ 16*(A+B*(r+2^(k+l)*z))=2^(k+4)*d ∧
      3^(k+4)*d=rho+2^l*v := by
  let M := (2:Nat)^l
  let H := k+4
  let P := (2:Nat)^k
  obtain ⟨alpha,halpha,ha⟩ := DyadicSelector.existsAffine 0 (3^H) rho l (odd3 H)
  have he : (3^H*alpha)%M=rho := by
    rw [Nat.mod_eq_of_lt bound] at ha
    simpa [M] using ha
  have twoM : 2 ∣ M := by
    unfold M
    obtain ⟨s,hs⟩ : ∃ s : Nat, l=s+1 := ⟨l-1,by omega⟩
    rw [hs,Nat.pow_succ]
    exact ⟨2^s,Nat.mul_comm _ _⟩
  have ae : alpha%2=1 := by
    have ee := congrArg (fun x : Nat => x%2) he
    change (3^H*alpha%M)%2=rho%2 at ee
    rw [Nat.mod_mod_of_dvd _ twoM,Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod,oddExit] at ee
    exact ee
  have alpha2 : 0<alpha := by omega
  have fac : (2:Nat)^(k+l)=P*M := by
    unfold P M
    rw [Nat.pow_add]
  obtain ⟨r,rr,hh⟩ := DyadicSelector.existsAffine A B (P*alpha) (k+l) odd
  refine ⟨r,rr,?_⟩
  intro z
  let T := r+2^(k+l)*z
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
  have e9 : (3^H*d)%M=rho := by
    unfold d
    rw [Nat.mul_add,show 3^H*(M*(C/(P*M)))=M*(3^H*(C/(P*M))) by ac_rfl,Nat.add_mul_mod_self_left]
    exact he
  refine ⟨d,3^H*d/M,(Nat.le_trans alpha2 (Nat.le_add_right _ _)),?_,?_⟩
  · change 16*C=2^(k+4)*d
    rw [Cval,Nat.pow_add]
    change 16*(2^k*d)=(2^k*16)*d
    ac_rfl
  · have eq := Nat.mod_add_div (3^H*d) M
    rw [e9] at eq
    exact eq.symm

#print axioms every
end GapTripleSelector
