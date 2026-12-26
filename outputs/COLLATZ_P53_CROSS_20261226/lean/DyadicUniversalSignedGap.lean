import DyadicUniversalGapV3
namespace DyadicUniversalSignedGap
open TerrasClock
set_option maxHeartbeats 600000
theorem cancelMod (J z g M : Nat) (MP : 0<M) (Z : z<M)
    (E : (J+g)%M=(z+g)%M) : J%M=z := by
  let c:=M-g%M
  have P := Nat.mod_lt g MP
  have R := Nat.mod_add_div g M
  have Q : g+c=M*(g/M+1) := by
    unfold c
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have F := Nat.add_mod_eq_add_mod_right c E
  rw [Nat.add_assoc,Nat.add_assoc,Q,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt Z] at F
  exact F
theorem universal (b : Int) :
    ∃ k z : Nat, z<2^k ∧ ∀ H J : Nat, H%2^k=z →
      (J:Int)=(H:Int)+b → orbit H k=orbit J k := by
  by_cases B : 0≤b
  · let g:=b.natAbs
    have B' : (g:Int)=b := Int.natAbs_of_nonneg B
    obtain ⟨k,z,Z,F⟩ := DyadicUniversalGapV3.universal g
    refine ⟨k,z,Z,?_⟩
    intro H J E A
    have J' : J=H+g := by omega
    have H' := Nat.mod_add_div H (2^k)
    rw [E] at H'
    rw [J',←H',F]
  · let g:=(-b).natAbs
    have B' : (g:Int)=-b := Int.natAbs_of_nonneg (by omega)
    obtain ⟨k,z,Z,F⟩ := DyadicUniversalGapV3.universal g
    have M : 0<(2:Nat)^k := Nat.pow_pos (by decide)
    refine ⟨k,(z+g)%2^k,Nat.mod_lt _ M,?_⟩
    intro H J E A
    have H' : H=J+g := by omega
    rw [H'] at E
    have G : J%2^k=z := cancelMod J z g _ M Z E
    have J' := Nat.mod_add_div J (2^k)
    rw [G] at J'
    rw [H',←J']
    exact (F (J/2^k)).symm
end DyadicUniversalSignedGap
