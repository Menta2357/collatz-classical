import Sister2065
import Stress51R15Adaptive

namespace AdaptivePair2065
open TerrasClock CollatzCharacterBridge.CoberturaInverted

def W (s : Nat) := 492385451091805616441+984770902183611232881*s
def L8 (s : Nat) := 3^8*W s-1
def L9 (s : Nat) := 3^9*W s-1
def L10 (s : Nat) := 3^10*W s-1

private theorem pow3_odd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem factor : ∀ n : Nat, 0<n →
    ∃ h u : Nat, 0<u ∧ u%2=1 ∧ n=2^h*u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases odd : n%2=1
    · exact ⟨0,n,hn,odd,by simp⟩
    · have even : n%2=0 := by omega
      have hp : 0<n/2 := by omega
      have hlt : n/2<n := by omega
      obtain ⟨h,u,hu,hu2,eq⟩ := ih (n/2) hlt hp
      refine ⟨h+1,u,hu,hu2,?_⟩
      have htwo : n=2*(n/2) := by omega
      rw [htwo,eq,Nat.pow_succ]
      ac_rfl

theorem factorW (s : Nat) : ∃ h u : Nat, 0<u ∧ u%2=1 ∧ W s=2^h*u :=
  factor (W s) (by unfold W; omega)

theorem adjacent (h u k : Nat) (hu : 0<u)
    (hm : (3^h*(3^k*u))%4=3) :
    Converges (3^k*(2^h*u)-1) ↔ Converges (3^(k+1)*(2^h*u)-1) := by
  let v := 2^h*(3^k*u)
  have hv : 0<v := by
    dsimp [v]
    exact Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
  have left : 3^k*(2^h*u)-1=v-1 := by
    dsimp [v]
    congr 1
    ac_rfl
  have right : 3^(k+1)*(2^h*u)-1=3*(v-1)+2 := by
    have eq : 3^(k+1)*(2^h*u)=3*v := by
      dsimp [v]
      rw [Nat.pow_succ]
      ac_rfl
    omega
  have pair := Nexo51R15Adaptive.pairMeet h (3^k*u)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hu) hm
  constructor
  · intro hc
    rw [left] at hc
    have hs := (converges_shift _ (h+2)).mpr hc
    change orbit (v-1) (h+2) = orbit (3*(v-1)+2) (h+2) at pair
    rw [pair] at hs
    rw [right]
    exact (converges_shift _ (h+2)).mp hs
  · intro hc
    rw [right] at hc
    have hs := (converges_shift _ (h+2)).mpr hc
    change orbit (v-1) (h+2) = orbit (3*(v-1)+2) (h+2) at pair
    rw [← pair] at hs
    rw [left]
    exact (converges_shift _ (h+2)).mp hs

theorem split (s : Nat) :
    (Converges (L8 s) ↔ Converges (L9 s)) ∨
    (Converges (L9 s) ↔ Converges (L10 s)) := by
  obtain ⟨h,u,hu,hu2,hw⟩ := factorW s
  let M := 3^(h+8)*u
  have hm2 : M%2=1 := by
    dsimp [M]
    rw [Nat.mul_mod, pow3_odd (h+8), hu2]
  have hcase : M%4=1 ∨ M%4=3 := by omega
  rcases hcase with h1 | h3
  · right
    have hm : (3^h*(3^9*u))%4=3 := by
      have eq : 3^h*(3^9*u)=3*M := by
        dsimp [M]
        rw [Nat.pow_add]
        change 3^h*(19683*u)=3*((3^h*6561)*u)
        rw [show (19683:Nat)=3*6561 by decide]
        ac_rfl
      rw [eq, Nat.mul_mod, h1]
    simpa only [L9,L10,hw] using adjacent h u 9 hu hm
  · left
    have hm : (3^h*(3^8*u))%4=3 := by
      have eq : 3^h*(3^8*u)=M := by
        dsimp [M]
        rw [Nat.pow_add]
        change 3^h*(6561*u)=(3^h*6561)*u
        ac_rfl
      rw [eq]
      exact h3
    simpa only [L8,L9,hw] using adjacent h u 8 hu hm

#print axioms split
end AdaptivePair2065
