import GapSixMacro
import DyadicSelector
namespace GapSixSelector
private theorem odd27 (h : Nat) : (27:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp

theorem every (A B h : Nat) (odd : B%2=1) :
    ∃ r : Nat, r < 2^(5*h+7) ∧ ∀ t : Nat, ∃ d : Nat,
      A+B*(r+2^(5*h+7)*t)=32^h*d ∧ (27^h*d)%128=54 := by
  let P := (32:Nat)^h
  have fac : (2:Nat)^(5*h+7)=P*128 := by
    unfold P
    rw [Nat.pow_add,Nat.pow_mul]
  obtain ⟨alpha,ha,hAlpha⟩ := DyadicSelector.existsAffine 0 (27^h) 54 7 (odd27 h)
  have he : (27^h*alpha)%128=54 := by simpa using hAlpha
  obtain ⟨r,rr,hr⟩ := DyadicSelector.existsAffine A B (P*alpha) (5*h+7) odd
  have lo : P*alpha<P*128 :=
    Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))
  have hr' : (A+B*r)%(P*128)=P*alpha := by
    rw [fac,Nat.mod_eq_of_lt lo] at hr
    exact hr
  refine ⟨r,rr,?_⟩
  intro t
  let C := A+B*(r+2^(5*h+7)*t)
  have hc : C%(P*128)=P*alpha := by
    unfold C
    rw [Nat.mul_add,←Nat.add_assoc,fac]
    rw [show B*(P*128*t)=(P*128)*(B*t) by ac_rfl,Nat.add_mul_mod_self_left]
    exact hr'
  let d := alpha+128*(C/(P*128))
  refine ⟨d,?_,?_⟩
  · change C=P*d
    have q := Nat.mod_add_div C (P*128)
    rw [hc] at q
    unfold d
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact q.symm
  · unfold d
    rw [Nat.mul_add,show 27^h*(128*(C/(P*128)))=128*(27^h*(C/(P*128))) by ac_rfl,Nat.add_mul_mod_self_left]
    exact he

theorem meeting (s b h : Nat) (hs : 16 ≤ s) (odd : b%2=1) :
    ∃ r : Nat, r < 2^(5*h+7) ∧ ∀ t : Nat,
      let q := s+b*(r+2^(5*h+7)*t)
      TerrasClock.orbit (q-6) (5*h+7)=TerrasClock.orbit q (5*h+7) := by
  have hb : (5*b)%2=1 := by rw [Nat.mul_mod,odd]
  obtain ⟨r,hr,book⟩ := every (5*s-76) (5*b) h hb
  refine ⟨r,hr,?_⟩
  intro t
  let T := r+2^(5*h+7)*t
  obtain ⟨d,eq,ex⟩ := book t
  change 5*s-76+(5*b)*T=32^h*d at eq
  have q : 5*(s+b*T)=76+32^h*d := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  exact GapSixMacro.exit h d (s+b*T) q ex

#print axioms every
#print axioms meeting
end GapSixSelector
