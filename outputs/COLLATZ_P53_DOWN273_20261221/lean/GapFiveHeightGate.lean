import Lean
namespace GapFiveHeightGate

def D (u : Nat) := 249322817956833+617673396283947*u

theorem guard (u : Nat) : D u%32768=0 ↔ u%32768=2013 := by
  have E : (D u*1155)%32768=(30755+u)%32768 := by
    unfold D
    rw [Nat.add_mul,show 617673396283947*u*1155=(617673396283947*1155)*u by ac_rfl,
      Nat.add_mod, Nat.mul_mod (617673396283947*1155) u 32768,
      show 249322817956833*1155%32768=30755 by decide,
      show (617673396283947*1155)%32768=1 by decide,Nat.one_mul,Nat.mod_mod,Nat.add_mod_mod]
  constructor
  · intro h
    have H := Nat.mul_mod (D u) 1155 32768
    rw [h,Nat.zero_mul,Nat.zero_mod,E] at H
    omega
  · intro h
    unfold D
    rw [Nat.add_mod,Nat.mul_mod 617673396283947 u 32768,h]

theorem exactParam (u : Nat) : 32768 ∣ D u ↔ ∃ t : Nat, u=2013+32768*t := by
  rw [Nat.dvd_iff_mod_eq_zero, guard]
  constructor
  · intro h
    exact ⟨u/32768,by omega⟩
  · rintro ⟨t,rfl⟩
    omega

#print axioms guard
#print axioms exactParam
end GapFiveHeightGate
