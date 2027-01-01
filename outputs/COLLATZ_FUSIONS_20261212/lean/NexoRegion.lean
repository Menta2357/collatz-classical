import NexoRegionOddRun
import NexoRegionBridge

namespace CollatzCharacterBridge.NexoRegion

open CoberturaV4Kernel
open TerrasClock (orbit shortcut shortcut_even shortcut_odd)

private theorem converges_of_smaller_even {n : Nat}
    (positive : 0 < n) (even : n % 2 = 0)
    (smaller : ∀ m < n, 0 < m → C m) : C n := by
  have step := shortcut_even even
  exact (C_step n).mp (smaller _ (by omega) (by omega))

private theorem converges_of_smaller_modFourOne {n : Nat}
    (large : 1 < n) (phase : n % 4 = 1)
    (smaller : ∀ m < n, 0 < m → C m) : C n := by
  have first := shortcut_odd (show n % 2 = 1 by omega)
  have second := shortcut_even (show shortcut n % 2 = 0 by omega)
  exact (C_step n).mp ((C_step _).mp (smaller _ (by omega) (by omega)))

/-- In the phase n ≡ 2 mod 3 the odd predecessor is smaller than n. -/
private theorem converges_of_smaller_modThreeTwo {n : Nat}
    (large : 1 < n) (phase : n % 3 = 2)
    (smaller : ∀ m < n, 0 < m → C m) : C n := by
  let m := (2*n-1)/3
  have eq : 3*m+1=2*n := by dsimp [m]; omega
  have step := shortcut_odd (show m % 2 = 1 by omega)
  have landing : shortcut m=n := by omega
  rw [←landing]
  exact (C_step m).mpr (smaller m (by omega) (by omega))

/-- The two physical odd steps from n match the even lift of Y(t).
The input X(t) is a separate even lift of 2n+1. -/
private theorem transfer_even_lifts {v n : Nat} (ih : IH v)
    (phase : n % 4 = 3) (three : n % 3 = 0)
    (bound : 171*(n+1) ≤ v) (next : C (2*n+1)) : C n := by
  let t := 4*n/3
  have integral : 3*t=4*n := by dsimp [t]; omega
  have price : t<v := by omega
  have source : X t=2^1*(2*n+1) := by
    change 3*t+2=2^1*(2*n+1)
    simp only [Nat.pow_one]
    omega
  have first := shortcut_odd (show n % 2 = 1 by omega)
  have second := shortcut_odd (show shortcut n % 2 = 1 by omega)
  have target : Y t=2^4 * shortcut (shortcut n) := by
    change 27*t+20=2^4 * shortcut (shortcut n)
    simp only [Nat.reducePow]
    omega
  have hX : C (X t) := by
    rw [source,two_pow_converges]
    exact next
  have hY : C (Y t) := ih t price hX
  rw [target,two_pow_converges] at hY
  exact (C_step n).mp ((C_step _).mp hY)

/-- The closed regional bound follows from earlier transfers alone.
Induction on n uses the same fixed v at every recursive call. -/
theorem converges_of_le {v : Nat} (ih : IH v) :
    ∀ n : Nat, 0<n → 171*(n+1)≤v → C n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    intro positive bound
    have earlier : ∀ m < n, 0<m → C m := fun m lt pos =>
      smaller m lt pos (by omega)
    by_cases one : n=1
    · subst n
      exact ⟨0,rfl⟩
    by_cases even : n%2=0
    · exact converges_of_smaller_even positive even earlier
    by_cases phaseOne : n%4=1
    · exact converges_of_smaller_modFourOne (by omega) phaseOne earlier
    have phase : n%4=3 := by omega
    have previous : C (n-1) := earlier _ (by omega) (by omega)
    rcases NexoRegionOddRun.converges_or_large_div ih phase bound previous with hit | div
    · exact hit
    obtain ⟨k,shape⟩ := div
    have kpos : 0<k := by omega
    by_cases threeOne : n%3=1
    · exact NexoRegionBridge.bridge ih kpos threeOne shape (by omega)
        (earlier (512*k-1) (by omega) (by omega))
    by_cases threeZero : n%3=0
    · apply transfer_even_lifts ih phase threeZero bound
      exact NexoRegionBridge.bridge (k:=2*k) ih (by omega) (by omega) (by omega) (by omega)
        (earlier (512*(2*k)-1) (by omega) (by omega))
    exact converges_of_smaller_modThreeTwo (by omega) (by omega) earlier

theorem ih_implies_region {v : Nat} (ih : IH v) : Region v :=
  fun n pos bound => converges_of_le ih n pos (Nat.le_of_lt bound)

end CollatzCharacterBridge.NexoRegion
