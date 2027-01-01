import ShadowRank2AtlasComplete
import Base0Exterior6
namespace ShadowRankHighSix
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Exterior6 (a u L t v r s xa_xu xL_yu xL_xs yL_s xv_s xt_xa yt_xr xv_xxr yv_yr ya_yr)
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Pay (j : Nat) : Prop := ∀ i, Clean i → 2*i+1≤2^204*(2*(a j)+1) → Transfer i
private theorem paidU (j : Nat) (pay : Pay j) : Transfer (u j) :=
  pay _ (by unfold Clean u; omega) (by unfold a u; omega)
private theorem paidV (j : Nat) (pay : Pay j) : Transfer (v j) := by
  apply ShadowRank1AtlasComplete.rank1 _ (by unfold v; omega) (by unfold v; omega)
  intro k cl bound
  exact pay k cl (Nat.le_trans bound (by unfold a v; omega))
private theorem paidL (j : Nat) (pay : Pay j) (phase : j%3≠0) : Transfer (L j) := by
  apply ShadowRank2AtlasComplete.bounded _ (by unfold L; omega) (by unfold L; omega)
  intro k cl bound
  exact pay k cl (Nat.le_trans bound (by unfold a L; omega))
private theorem paidT (j : Nat) (pay : Pay j) (phase : j%3≠2) : Transfer (t j) := by
  apply ShadowRank2AtlasComplete.bounded _ (by unfold t; omega) (by unfold t; omega)
  intro k cl bound
  exact pay k cl (Nat.le_trans bound (by unfold a t; omega))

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

private theorem xL_from_u (j : Nat) (pay : Pay j)
    (hx : Converges (X (a j))) : Converges (X (L j)) := by
  have atU := (converges_shift _ 2).mpr hx
  rw [(xa_xu j).1] at atU
  have atYU := paidU j pay atU
  exact (converges_shift _ 9).mp (by rwa [(xL_yu j).1])

private theorem finish_from_L (j : Nat) (pay : Pay j)
    (hL : Transfer (L j)) (hxL : Converges (X (L j))) :
    Converges (Y (a j)) := by
  have atYL := hL hxL
  have reachedS := (converges_shift _ 10).mpr atYL
  rw [(yL_s j).1] at reachedS
  have hxV : Converges (X (v j)) :=
    (converges_shift _ 4).mp (by rwa [(xv_s j).1])
  have atYV := paidV j pay hxV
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

private theorem xR_from_t (j : Nat) (pay : Pay j) (phase : j%3≠2)
    (hx : Converges (X (a j))) : Converges (X (r j)) := by
  have hxt : Converges (X (t j)) :=
    (converges_shift _ 4).mp (by rwa [(xt_xa j).1])
  have hyt := paidT j pay phase hxt
  have reached := (converges_shift _ 9).mpr hyt
  rwa [(yt_xr j).1] at reached

private theorem finish_from_r (j h c : Nat) (pay : Pay j)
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
  have atYV := paidV j pay hxV
  have reachedR := (converges_shift _ 6).mpr atYV
  rw [(yv_yr j).1] at reachedR
  exact (converges_shift _ 5).mp (by rwa [(ya_yr j).1])

theorem transfer (j : Nat) (pay : Pay j) : Transfer (a j) := by
  intro hx
  by_cases goodL : j%3≠0
  · exact finish_from_L j pay (paidL j pay goodL) (xL_from_u j pay hx)
  have zero : j%3=0 := by omega
  obtain ⟨h,c,odd,entryD⟩ := dyadicFactor (6+81*j) (by omega)
  rcases phaseEither h c odd with first | second
  · exact finish_from_L j pay (L_direct j h c entryD odd first)
      (xL_from_u j pay hx)
  · exact finish_from_r j h c pay entryD odd second
      (xR_from_t j pay (by omega) hx)


end ShadowRankHighSix
