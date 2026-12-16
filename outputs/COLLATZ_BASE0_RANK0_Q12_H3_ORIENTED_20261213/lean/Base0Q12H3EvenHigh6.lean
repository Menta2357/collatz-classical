import Base0Q12H3EvenHigh

namespace Base0Q12H3EvenHigh6

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Q12H3Even (CleanOdd)
open Base0Exterior6 (a u L t v r s xa_xu xL_yu xL_xs yL_s xv_s xt_xa yt_xr xv_xxr yv_yr ya_yr)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem u_transfer (clean : CleanOdd) (j : Nat) : Transfer (u j) := by
  exact clean _ (by unfold u; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold u at modEq; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; unfold u at modEq; omega)
    (by unfold u; omega) (by unfold u; omega)
    (by intro q eq; unfold u Base0Corte58Q12.aQ at eq; omega)

theorem L_transfer (clean : CleanOdd) (j : Nat) (phase : j%3≠0) : Transfer (L j) := by
  by_cases one : j%3=1
  · rw [show L j=66+96*(45+128*(j/3)) by unfold L; omega]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (45+128*(j/3))
  · have two : j%3=2 := by omega
    rw [show L j=34+192*(44+64*(j/3)) by unfold L; omega]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (44+64*(j/3))

theorem t_transfer (clean : CleanOdd) (j : Nat) (phase : j%3≠2) : Transfer (t j) := by
  by_cases zero : j%3=0
  · rw [show t j=34+192*(8*(j/3)) by unfold t; omega]
    exact Base0Q12H3EvenRank2S0.transfer34_192 clean (8*(j/3))
  · have one : j%3=1 := by omega
    rw [show t j=66+96*(5+16*(j/3)) by unfold t; omega]
    exact Base0Q12H3EvenRank2S0.transfer66_96 clean (5+16*(j/3))

theorem v_transfer (clean : CleanOdd) (j : Nat) : Transfer (v j) := by
  exact Base0Q12H3EvenRank1Complete.transferMult4 clean _
    (by unfold v; omega) (by unfold v; omega)

private theorem dyadicFactor (n : Nat) (positive : 0<n) :
    ∃ h c : Nat, c%2=1 ∧ n=2^h*c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,odd,by simp⟩
    · obtain ⟨h,c,hc,eq⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨h+1,c,hc,?_⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2*(2^h*c) := by rw [eq]
        _ = 2^(h+1)*c := by rw [Nat.pow_succ]; ac_rfl

private theorem phaseEither (h c : Nat) (odd : c%2=1) :
    (3^(h+2)*c)%4=3 ∨ (3^h*(3*c))%4=3 := by
  have powodd : (3^h)%2=1 := by simp [Nat.pow_mod]
  have dodd : (3^h*c)%2=1 := by
    rw [Nat.mul_mod, powodd, odd]
  have eqA : 3^(h+2)*c = 9*(3^h*c) := by
    rw [Nat.pow_add, show (3:Nat)^2=9 by decide]
    ac_rfl
  have eqB : 3^h*(3*c) = 3*(3^h*c) := by ac_rfl
  rw [eqA, eqB]
  omega

private theorem suffixConverges {x h c : Nat}
    (entry : x+1=2^h*c) (odd : c%2=1) (phase : (3^h*c)%4=3) :
    Converges (3*x+2) ↔ Converges x := by
  obtain ⟨large,small⟩ := Base0Direct27.suffixBooks entry odd phase
  constructor
  · intro hx
    have reached := (converges_shift _ (h+2)).mpr hx
    rw [large.1] at reached
    exact (converges_shift _ (h+2)).mp (by rwa [small.1])
  · intro hx
    have reached := (converges_shift _ (h+2)).mpr hx
    rw [small.1] at reached
    exact (converges_shift _ (h+2)).mp (by rwa [large.1])

private theorem xL_from_u (clean : CleanOdd) (j : Nat)
    (hx : Converges (X (a j))) : Converges (X (L j)) := by
  have atU := (converges_shift _ 2).mpr hx
  rw [(xa_xu j).1] at atU
  have atYU := u_transfer clean j atU
  exact (converges_shift _ 9).mp (by rwa [(xL_yu j).1])

private theorem finish_from_L (clean : CleanOdd) (j : Nat)
    (hL : Transfer (L j)) (hxL : Converges (X (L j))) :
    Converges (Y (a j)) := by
  have atYL := hL hxL
  have reachedS := (converges_shift _ 10).mpr atYL
  rw [(yL_s j).1] at reachedS
  have hxV : Converges (X (v j)) :=
    (converges_shift _ 4).mp (by rwa [(xv_s j).1])
  have atYV := v_transfer clean j hxV
  have reachedR := (converges_shift _ 6).mpr atYV
  rw [(yv_yr j).1] at reachedR
  exact (converges_shift _ 5).mp (by rwa [(ya_yr j).1])

private theorem L_direct (j h c : Nat)
    (entryD : 6+81*j=2^h*c) (odd : c%2=1)
    (phase : (3^(h+2)*c)%4=3) : Transfer (L j) := by
  have entryS : s j+1=2^(h+2)*c := by
    calc
      s j+1 = 4*(6+81*j) := by unfold s; omega
      _ = 4*(2^h*c) := by rw [entryD]
      _ = 2^(h+2)*c := by
        rw [Nat.pow_add, show (2:Nat)^2=4 by decide]
        ac_rfl
  intro hx
  have reached := (converges_shift _ 10).mpr hx
  rw [(xL_xs j).1] at reached
  change Converges (3*s j+2) at reached
  have hs : Converges (s j) :=
    (suffixConverges entryS odd phase).mp reached
  exact (converges_shift _ 10).mp (by rwa [(yL_s j).1])

private theorem xR_from_t (clean : CleanOdd) (j : Nat) (phase : j%3≠2)
    (hx : Converges (X (a j))) : Converges (X (r j)) := by
  have hxt : Converges (X (t j)) :=
    (converges_shift _ 4).mp (by rwa [(xt_xa j).1])
  have hyt := t_transfer clean j phase hxt
  have reached := (converges_shift _ 9).mpr hyt
  rwa [(yt_xr j).1] at reached

private theorem finish_from_r (clean : CleanOdd) (j h c : Nat)
    (entryD : 6+81*j=2^h*c) (odd : c%2=1)
    (phase : (3^h*(3*c))%4=3)
    (hxR : Converges (X (r j))) : Converges (Y (a j)) := by
  have entryXR : X (r j)+1=2^h*(3*c) := by
    calc
      X (r j)+1 = 3*(6+81*j) := by unfold X r; omega
      _ = 3*(2^h*c) := by rw [entryD]
      _ = 2^h*(3*c) := by ac_rfl
  have odd3 : (3*c)%2=1 := by omega
  have hxxr := (suffixConverges entryXR odd3 phase).mpr hxR
  change Converges (X (X (r j))) at hxxr
  have hxV : Converges (X (v j)) :=
    (converges_shift _ 6).mp (by rwa [(xv_xxr j).1])
  have atYV := v_transfer clean j hxV
  have reachedR := (converges_shift _ 6).mpr atYV
  rw [(yv_yr j).1] at reachedR
  exact (converges_shift _ 5).mp (by rwa [(ya_yr j).1])

theorem transfer6 (clean : CleanOdd) (j : Nat) : Transfer (a j) := by
  intro hx
  by_cases goodL : j%3≠0
  · exact finish_from_L clean j (L_transfer clean j goodL) (xL_from_u clean j hx)
  have zero : j%3=0 := by omega
  obtain ⟨h,c,odd,entryD⟩ := dyadicFactor (6+81*j) (by omega)
  rcases phaseEither h c odd with first | second
  · exact finish_from_L clean j (L_direct j h c entryD odd first)
      (xL_from_u clean j hx)
  · exact finish_from_r clean j h c entryD odd second
      (xR_from_t clean j (by omega) hx)


end Base0Q12H3EvenHigh6
