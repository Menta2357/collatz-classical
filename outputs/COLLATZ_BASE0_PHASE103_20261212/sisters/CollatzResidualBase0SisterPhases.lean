import Base0SisterPhases
import CollatzResidualBase0Reserve15Whole

namespace CollatzResidualBase0SisterPhases
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Regional574 Base0SisterPhases
open Base0Reserve15Witness (Outside)
set_option maxHeartbeats 0

def Five (t : Nat) : Prop :=
  t%4096=1644 ∨ t%8192=620 ∨ t%8192=4716 ∨ t%16384=2668 ∨ t%16384=10860

def Added (i : Nat) : Prop := ∃ t, Five t ∧ i=w t
def Covered0 (i : Nat) : Prop := CollatzResidualBase0Reserve15Whole.Covered0 i ∨ Added i
def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬Covered0 i → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  rcases h with old | ⟨t,_,rfl⟩
  · exact CollatzResidualBase0Reserve15Whole.support old
  · unfold w; omega

theorem five_transfer (base : Outside) {t : Nat} (h : Five t) : Transfer (w t) := by
  change Transfer (63484+73728*t)
  rcases h with h | h | h | h | h
  · have hh : t = H10S1.t (t/4096) := by unfold H10S1.t; omega
    rw [hh, ← (H10S1.historical _).1]
    exact H10S1.transfer base _
  · have hh : t = H11S1.t (t/8192) := by unfold H11S1.t; omega
    rw [hh, ← (H11S1.historical _).1]
    exact H11S1.transfer base _
  · have hh : t = H11S3.t (t/8192) := by unfold H11S3.t; omega
    rw [hh, ← (H11S3.historical _).1]
    exact H11S3.transfer base _
  · have hh : t = H12S1.t (t/16384) := by unfold H12S1.t; omega
    rw [hh, ← (H12S1.historical _).1]
    exact H12S1.transfer base _
  · have hh : t = H12S3.t (t/16384) := by unfold H12S3.t; omega
    rw [hh, ← (H12S3.historical _).1]
    exact H12S3.transfer base _

theorem six_exact (t : Nat) :
    (Five t ∨ t%4096=3692) ↔ (t%1024=620 ∧ t%8192≠6764) := by
  have a : t%1024=(t%16384)%1024 := (Nat.mod_mod_of_dvd _ (by decide : 1024 ∣ 16384)).symm
  have b : t%4096=(t%16384)%4096 := (Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 16384)).symm
  have c : t%8192=(t%16384)%8192 := (Nat.mod_mod_of_dvd _ (by decide : 8192 ∣ 16384)).symm
  unfold Five
  rw [a,b,c]
  omega

theorem high_iff (t : Nat) (phase : t%1024=620) :
    (1884+2187*t)%8192=0 ↔ t%8192=6764 := by
  let k := t/1024
  have ht : t=620+1024*k := by dsimp [k]; omega
  have hB : 1884+2187*t=1024*(1326+2187*k) := by omega
  have u : (1884+2187*t)%8192 = 1024*((1326+2187*k)%8) := by
    rw [hB, show 8192=1024*8 by decide, Nat.mul_mod_mul_left]
  have v : t%8192=620+1024*(k%8) := by omega
  have z : (1326+2187*k)%8=(6+3*(k%8))%8 := by omega
  rw [u,v,z]
  omega

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible (fun c => out (support c))

theorem remaining_iff : CollatzResidualBase0Reserve15Whole.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rk el free
    exact old i rk el (fun h => free (Or.inl h))
  · intro rest i rk el free
    by_cases h : Added i
    · obtain ⟨x,hx,rfl⟩ := h
      exact five_transfer (outside rest) hx
    · exact rest i rk el (fun c => c.elim free h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Reserve15Whole.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0SisterPhases
