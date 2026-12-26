import ShadowBurdaDyadicGapWordExact
namespace ShadowBurdaDyadicGapWordOrigin
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck
open ShadowBurdaDyadicGapMixedGrowthV2 (M)
open ShadowBurdaDyadicGapWord (Follows)
open ShadowBurdaDyadicGapWordBookV2 (D)
set_option maxHeartbeats 5000000
def idx (s : Nat) := 2413+4096*s
def low (s : Nat) := 11600+19683*s
theorem books (s : Nat) : orbit (Y (idx s)) 12=low s ∧ orbit (X (idx s)) 12=low s+3 := by
  have A := meet_sound ⟨65171,110592⟩ 12 ⟨11600,19683⟩ 0 (by decide +kernel) s
  have B := meet_sound ⟨7241,12288⟩ 12 ⟨11603,19683⟩ 0 (by decide +kernel) s
  change orbit (65171+110592*s) 12=11600+19683*s at A
  change orbit (7241+12288*s) 12=11603+19683*s at B
  unfold idx low
  change orbit (27*(2413+4096*s)+20) 12=11600+19683*s ∧
    orbit (3*(2413+4096*s)+2) 12=11600+19683*s+3
  rw [show 27*(2413+4096*s)+20=65171+110592*s by omega,
      show 3*(2413+4096*s)+2=7241+12288*s by omega]
  exact ⟨A,by simpa only [show 11603+19683*s=11600+19683*s+3 by omega] using B⟩
theorem liftWord (w : List Bool) :
    ∃ s0 : Nat, s0<D w ∧ ∀ t : Nat,
      let s:=s0+D w*t
      Follows (low s) w ∧ orbit (Y (idx s)) 12=low s ∧
      orbit (X (idx s)) 12=low s+3 := by
  obtain ⟨a,al,H⟩ := ShadowBurdaDyadicGapWordExact.cylinder w
  have F : D w=2^(14*w.length) := by unfold D M; rw [Nat.pow_mul]
  obtain ⟨s0,sl,E⟩ := DyadicSelector.existsAffine 11600 19683 a (14*w.length) (by decide)
  have E' : low s0%D w=a := by
    unfold low
    rw [F]
    exact E.trans (Nat.mod_eq_of_lt (by rwa [←F]))
  refine ⟨s0,by rwa [F],?_⟩
  intro t
  dsimp only
  have Q : low (s0+D w*t)=low s0+D w*(19683*t) := by
    unfold low; rw [Nat.mul_add]; ac_rfl
  have V : low (s0+D w*t)%D w=a := by rw [Q,Nat.add_mul_mod_self_left,E']
  exact ⟨(H _).mpr V,books _⟩
theorem liftFiltered (w : List Bool) :
    ∃ s0 : Nat, s0<3*D w ∧ ∀ t : Nat,
      let s:=s0+3*D w*t
      (idx s)%3=1 ∧ (idx s)%54≠9 ∧ Follows (low s) w ∧
      orbit (Y (idx s)) 12=low s ∧ orbit (X (idx s)) 12=low s+3 := by
  obtain ⟨s0,sl,H⟩ := liftWord w
  have F : D w=2^(14*w.length) := by unfold D M; rw [Nat.pow_mul]
  have md : (4096*D w)%3=1 ∨ (4096*D w)%3=2 := by
    rw [F,Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod (14*w.length) with E|E <;> rw [E] <;> decide
  obtain ⟨r,rl,R⟩ := ShadowBurdaAdjacentCRTV3.trit (idx s0) (4096*D w) md
  have bound : s0+D w*r<3*D w := by
    have V : D w*r+D w≤3*D w := by
      rw [←Nat.mul_succ,Nat.mul_comm 3]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨s0+D w*r,bound,?_⟩
  intro t
  dsimp only
  have eq : s0+D w*r+3*D w*t=s0+D w*(r+3*t) := by rw [Nat.mul_add]; ac_rfl
  have J : idx (s0+D w*r+3*D w*t)%3=1 := by
    have Q : idx (s0+D w*r+3*D w*t)=idx s0+(4096*D w)*r+3*(4096*D w*t) := by
      unfold idx; simp only [Nat.mul_add]; ac_rfl
    rw [Q,Nat.add_mul_mod_self_left,R]
  exact ⟨J,by omega,by rw [eq]; exact H (r+3*t)⟩
end ShadowBurdaDyadicGapWordOrigin
