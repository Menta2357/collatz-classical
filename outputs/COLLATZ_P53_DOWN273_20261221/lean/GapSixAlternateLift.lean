import GapSixAllWordsAt
import GapSixSecondAlternate
namespace GapSixAlternateLift
open TerrasClock (orbit)

private theorem odd3 (h : Nat) : (3:Nat)^h % 2=1 := by rw [Nat.pow_mod]; simp

theorem terminal (h : Nat) :
    ∃ v : Nat, v<2^(2*h+13) ∧ v%128=96 ∧
      ∀ S : Nat, S%2^(2*h+13)=v → ∃ k, orbit (S-6) k=orbit S k := by
  let H := (4:Nat)^h
  let M := (2:Nat)^(2*h+6)
  have f : M=H*64 := by
    unfold M H
    rw [Nat.pow_add,Nat.pow_mul]
    <;> rfl
  have fab : (2:Nat)^(2*h+13)=128*M := by
    unfold M
    rw [show 2*h+13=7+(2*h+6) by omega,Nat.pow_add]
    <;> rfl
  obtain ⟨alpha,ha,E⟩ := DyadicSelector.existsAffine 0 (3^h) 10 6 (odd3 h)
  have E' : (3^h*alpha)%64=10 := by simpa using E
  obtain ⟨r,rr,hr⟩ := DyadicSelector.existsAffine 6 9 (H*alpha) (2*h+6) (by decide)
  have lo : H*alpha<M := by
    rw [f]
    exact Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))
  rw [Nat.mod_eq_of_lt lo] at hr
  have hr' : (9*r+6)%M=H*alpha := by simpa [M,Nat.add_comm] using hr
  let v := 96+128*r
  have hv : v<2^(2*h+13) := by
    rw [fab]
    change r<M at rr
    unfold v
    omega
  have R : v%128=96 := by unfold v; omega
  refine ⟨v,hv,R,?_⟩
  intro S hs
  rw [fab] at hs
  let t := S/(128*M)
  let q := r+M*t
  have sq : S=96+128*q := by
    have X := Nat.mod_add_div S (128*M)
    rw [hs] at X
    change v+128*M*t=S at X
    rw [←X]
    unfold v q
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc]
  have e : (9*q+6)%M=H*alpha := by
    unfold q
    rw [Nat.mul_add,Nat.add_right_comm,show 9*(M*t)=M*(9*t) by ac_rfl,Nat.add_mul_mod_self_left]
    exact hr'
  let c := (9*q+6)/M
  let d := alpha+64*c
  have qd : 9*q+6=4^h*d := by
    change 9*q+6=H*d
    have Z := Nat.mod_add_div (9*q+6) M
    rw [e] at Z
    change H*alpha+M*c=9*q+6 at Z
    rw [f] at Z
    calc
      9*q+6 = H*alpha+(H*64)*c := Z.symm
      _ = H*d := by unfold d; rw [Nat.mul_add,←Nat.mul_assoc]
  have D : (3^h*d)%64=10 := by
    unfold d
    rw [Nat.mul_add,show 3^h*(64*c)=64*(3^h*c) by ac_rfl,Nat.add_mul_mod_self_left]
    exact E'
  have de : 3^h*d=10+64*(3^h*d/64) := by
    have ee := Nat.mod_add_div (3^h*d) 64
    rw [D] at ee
    exact ee.symm
  refine ⟨7+2*h+6,?_⟩
  rw [sq,show 96+128*q-6=90+128*q by omega]
  exact GapSixSecondAlternate.exit q h d _ qd de

theorem meeting (w : List Bool) (h s b : Nat) (odd : b%2=1) :
    ∃ r : Nat, r<GapSixAllWordsAt.modulus (2*h+13) w ∧ ∀ t : Nat,
      let q := s+b*(r+GapSixAllWordsAt.modulus (2*h+13) w*t)
      ∃ k : Nat, orbit (q-6) k=orbit q k := by
  obtain ⟨v,hv,_,T⟩ := terminal h
  exact GapSixAllWordsAt.meeting (2*h+13) w v s b hv T odd

#print axioms terminal
#print axioms meeting
end GapSixAlternateLift
