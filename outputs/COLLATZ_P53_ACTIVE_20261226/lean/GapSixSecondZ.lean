import GapSixSecondCorridor
import DyadicSelector
namespace GapSixSecondZ
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem entry (t : Nat) :
    orbit (8+36*t) 2=2+9*t ∧ orbit (2+4*t) 2=2+3*t :=
  ⟨meet_sound ⟨8,36⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) t,(GapSixSecondCorridor.enter t).1⟩

theorem exit (h d q : Nat) (ok : 3^(h+1)*d=10+64*q) :
    orbit (8+36*(4^h*d)) (2+2*h+6)=orbit (2+4*(4^h*d)) (2+2*h+6) := by
  have E := entry (4^h*d)
  have J := GapSixSecondCorridor.jump h (3*d)
  have ex : 3^h*(3*d)=10+64*q := by rwa [←Nat.mul_assoc,←Nat.pow_succ]
  rw [orbit_add,orbit_add,orbit_add,orbit_add,E.1,E.2,
    show 9*(4^h*d)=3*(4^h*(3*d)) by change (3*3)*(4^h*d)=3*(4^h*(3*d)); ac_rfl,
    show 3*(4^h*d)=4^h*(3*d) by ac_rfl,J.1,J.2,ex,
    show 2+3*(10+64*q)=32+192*q by omega,show 2+(10+64*q)=12+64*q by omega]
  exact GapSixSecondCorridor.direct q
private theorem odd3 (h : Nat) : (3:Nat)^h % 2=1 := by rw [Nat.pow_mod]; simp
theorem terminal (h : Nat) :
    ∃ v : Nat, v<2^(2*h+8) ∧ v%4=2 ∧
      ∀ S : Nat, S%2^(2*h+8)=v → ∃ k, orbit (9*S-10) k=orbit S k := by
  let H := (4:Nat)^h
  let M := (2:Nat)^(2*h+8)
  have f : M=256*H := by
    unfold M H
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
  have H4 : 0<H := Nat.pow_pos (by decide)
  obtain ⟨alpha,ha,E⟩ := DyadicSelector.existsAffine 0 (3^(h+1)) 10 6 (odd3 (h+1))
  have E' : (3^(h+1)*alpha)%64=10 := by simpa using E
  let v := 2+4*(H*alpha)
  have hv : v<M := by
    have B : H*(alpha+1)≤H*64 := Nat.mul_le_mul_left H (by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H 64] at B
    unfold v
    rw [f]
    omega
  have vh : v%4=2 := by unfold v; omega
  refine ⟨v,hv,vh,?_⟩
  intro S hs
  change S%M=v at hs
  let c := S/M
  let d := alpha+64*c
  have ed : S=2+4*(H*d) := by
    have Q := Nat.mod_add_div S M
    rw [hs] at Q
    change v+M*c=S at Q
    rw [←Q,f]
    unfold v d
    rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc]
    congr 1
    rw [show 4*(H*(64*c))=(256*H)*c by
      change 4*(H*(64*c))=((4*64)*H)*c
      ac_rfl]
  have eg : (3^(h+1)*d)%64=10 := by
    unfold d
    rw [Nat.mul_add,show 3^(h+1)*(64*c)=64*(3^(h+1)*c) by ac_rfl,Nat.add_mul_mod_self_left]
    exact E'
  have Q : 3^(h+1)*d=10+64*(3^(h+1)*d/64) := by
    have ee := Nat.mod_add_div (3^(h+1)*d) 64
    rw [eg] at ee
    exact ee.symm
  refine ⟨2+2*h+6,?_⟩
  rw [ed, show 9*(2+4*(H*d))-10=8+36*(H*d) by omega]
  exact exit h d _ Q

#print axioms terminal
end GapSixSecondZ
