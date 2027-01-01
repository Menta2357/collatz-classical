import RedV45Forced
namespace RedV45
open AdaptiveOddRun
set_option maxHeartbeats 1500000
theorem forcedAffine (d c a b e f : Nat) (hd:0<d) (hc:0<c)
    (R:∀ t : Nat, e+2*(f*t)+c=3^d*(a+2*(b*t))) :
    let Q:=force d c (a%2) (e%2)
    d≤Q.1+1 ∧ 0<Q.2 ∧
    ∀ t : Nat, F (a+2*(b*t))=F a+coeff a b*t ∧
       F (e+2*(f*t))=F e+coeff e f*t ∧
       F e+coeff e f*t+Q.2=3^Q.1*(F a+coeff a b*t) := by
  let Q:=force d c (a%2) (e%2)
  have R0:e+c=3^d*a := by simpa using R 0
  have H:=arbitraryPhysical d c a e hd hc R0
  change d≤Q.1+1 ∧ 0<Q.2 ∧ _ at H
  refine ⟨H.1,H.2.1,?_⟩
  intro t
  have P:=arbitraryPhysical d c (a+2*(b*t)) (e+2*(f*t)) hd hc (R t)
  have ap:(a+2*(b*t))%2=a%2 := by omega
  have ep:(e+2*(f*t))%2=e%2 := by omega
  have EQ : force d c ((a+2*(b*t))%2) ((e+2*(f*t))%2)=Q := by rw [ap,ep]
  change d≤(force d c ((a+2*(b*t))%2) ((e+2*(f*t))%2)).1+1 ∧ _ at P
  rw [EQ] at P
  rw [scaled,scaled] at P
  exact ⟨scaled _ _ _,scaled _ _ _,P.2.2⟩
theorem twoForced (d c a b e f : Nat) (hd:2≤d) (hc:0<c) (hb:b%2=1)
    (R:∀ t : Nat, e+4*(f*t)+c=3^d*(a+4*(b*t))) :
    ∃ D C A B E G : Nat, 0<C ∧ B%2=1 ∧ ∀ t : Nat,
      orbit (a+4*(b*t)) 2=A+B*t ∧ orbit (e+4*(f*t)) 2=E+G*t ∧
      E+G*t+C=3^D*(A+B*t) := by
  let Q:=force d c (a%2) (e%2)
  have R1 : ∀ t : Nat, e+2*(2*f*t)+c=3^d*(a+2*(2*b*t)) := by
    intro t
    rw [show 2*(2*f*t)=4*(f*t) by simp only [Nat.mul_assoc];omega,show 2*(2*b*t)=4*(b*t) by simp only [Nat.mul_assoc];omega]
    exact R t
  -- Two factors of two are consumed by the two actual (not chosen) parity bits.
  have H:=forcedAffine d c a (2*b) e (2*f) (by omega) hc R1
  change d≤Q.1+1 ∧ 0<Q.2 ∧ _ at H
  have hc2 : 0<Q.1 := by omega
  have cd (x z : Nat) : coeff x (2*z)=2*coeff x z := by unfold coeff;split <;> ac_rfl
  have R2 : ∀ t : Nat, F e+2*(coeff e f*t)+Q.2=3^Q.1*(F a+2*(coeff a b*t)) := by
    intro t
    have :=(H.2.2 t).2.2
    rw [cd,cd,Nat.mul_assoc,Nat.mul_assoc] at this
    exact this
  let Q2:=force Q.1 Q.2 (F a%2) (F e%2)
  have J:=forcedAffine Q.1 Q.2 (F a) (coeff a b) (F e) (coeff e f) hc2 H.2.1 R2
  change Q.1≤Q2.1+1 ∧ 0<Q2.2 ∧ _ at J
  refine ⟨Q2.1,Q2.2,F (F a),coeff (F a) (coeff a b),F (F e),coeff (F e) (coeff e f),J.2.1,coeffOdd _ _ (coeffOdd _ _ hb),?_⟩
  intro t
  have L :=(H.2.2 t).1
  have M :=(H.2.2 t).2.1
  simp only [cd,Nat.mul_assoc] at L M
  change F (F (a+4*(b*t)))=F (F a)+coeff (F a) (coeff a b)*t ∧ F (F (e+4*(f*t)))=F (F e)+coeff (F e) (coeff e f)*t ∧ _
  rw [show 4*(b*t)=2*(2*(b*t)) by omega,show 4*(f*t)=2*(2*(f*t)) by omega,L,M]
  exact J.2.2 t
#print axioms forcedAffine
#print axioms twoForced
end RedV45
