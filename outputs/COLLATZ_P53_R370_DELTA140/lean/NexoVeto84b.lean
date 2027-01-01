import NexoBridge82
import K2Admit1137
namespace NexoVeto84
open NexoRest51 NexoCorridor50 K2Origin112
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
def Veto (z : Nat) := J z%3=2 ∨ J z%54=9
def Residual := ∀ i z, LiveNow i → Root i z → Veto z → Transfer i
theorem pay (rem : Outside) (i z : Nat) (r : Root i z) (ih : Below Corridor i)
    (ok : ¬Veto z) : Transfer (J z) := by
  have dv : 2^28 ∣ 9*J z+7 := by
    rw [jbook]
    exact dvd_mul_of_dvd_left (by decide +kernel : 2^28 ∣ 2^1102) _
  obtain ⟨live,off⟩ := K2Admit1137.admission _ dv (fun a => ok (.inl a)) (fun b => ok (.inr b))
  apply K2Band.cone Corridor phase (extra rem) i ih _ live off
  have e := NexoPrice52.jDown i z r
  unfold P53Balance.NewDown at e
  omega
theorem restore (rem : Outside) (res : Residual) : K2Golden149.Remaining := by
  have aux : ∀ b i, LiveNow i → Corridor i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i li ci hi
      obtain ⟨z,h⟩ := ci
      by_cases bad : Veto z
      · exact res i z li h bad
      have low : Below Corridor i := fun j lj cj lt => ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      exact NexoBridge82.step rem i z h low (pay rem i z h low bad)
  intro i li old
  by_cases ci : Corridor i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
theorem sufficient (rem : Outside) (res : Residual) : K2Golden149.Remaining := restore rem res
end NexoVeto84
