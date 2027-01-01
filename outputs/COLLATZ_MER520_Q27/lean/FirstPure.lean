import FirstDeficit

namespace MCycle
open TerrasClock (orbit oddCount orbit_add oddCount_add)
set_option maxHeartbeats 1500000

def Excess (v : Nat) := ∀ n : Nat, 0<n → 2^n<3^oddCount v n

/-- A finite marker with persistent excess can always be moved left until
    the preceding multiplier from v is at most one. -/
theorem moveLeft {v d : Nat} (mark : Excess (orbit v d)) :
    ∃ t ≤ d, 3^oddCount v t ≤ 2^t ∧ Excess (orbit v t) := by
  induction d using Nat.strongRecOn generalizing v with
  | ind d ih =>
    by_cases start : Excess v
    · exact ⟨0,Nat.zero_le _,Nat.le_refl 1,start⟩
    have lack : ∃ k, 0<k ∧ 3^oddCount v k ≤ 2^k := by
      apply Classical.byContradiction
      intro none
      exact start (fun k pos => Nat.lt_of_not_ge fun le => none ⟨k,pos,le⟩)
    obtain ⟨k,pos,h⟩ := lack
    rcases Nat.lt_trichotomy k d with before|same|after
    · have tail : Excess (orbit (orbit v k) (d-k)) := by
        rw [←orbit_add, show k+(d-k)=d by omega]
        exact mark
      obtain ⟨t,le,prior,pure⟩ := ih (d-k) (by omega) tail
      refine ⟨k+t,by omega,?_,by rw [orbit_add]; exact pure⟩
      rw [oddCount_add,Nat.pow_add,Nat.pow_add]
      exact Nat.mul_le_mul h prior
    · exact ⟨d,Nat.le_refl _,same ▸ h,mark⟩
    · have rest := mark (k-d) (by omega)
      have join : 3^oddCount v (d+(k-d)) ≤ 2^(d+(k-d)) := by
        rw [show d+(k-d)=k by omega]
        exact h
      rw [oddCount_add,Nat.pow_add,Nat.pow_add] at join
      refine ⟨d,Nat.le_refl _,?_,mark⟩
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans join (Nat.mul_le_mul_left _ (Nat.le_of_lt rest)))
        (Nat.pow_pos (by decide : 0<3))

theorem located {b : Nat} (gt : B ≤ b) (low : ∀ j, b≤orbit b j)
    (has : ∃ d, Excess (orbit b d))
    (cap : ∀ t, 24*2^t*orbit b t ≤ 25*3^oddCount b t*b) :
    ∃ k, (k=0 ∨ ad+cd≤k) ∧ b≤orbit b k ∧ 24*orbit b k≤25*b ∧
      3^oddCount b k ≤ 2^k ∧ Excess (orbit b k) := by
  obtain ⟨d,hd⟩ := has
  obtain ⟨k,_,deficit,pure⟩ := moveLeft hd
  refine ⟨k,?_,low k,?_,deficit,pure⟩
  · by_cases zero : k=0
    · exact Or.inl zero
    exact Or.inr (Nat.le_of_not_gt fun short =>
      (Nat.not_lt_of_ge deficit) (strictWindow gt low (by omega) short))
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k) (by decide : 0<2))
    calc
      _ = 24*2^k*orbit b k := by ac_rfl
      _ ≤ 25*3^oddCount b k*b := cap k
      _ ≤ 25*2^k*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ deficit)
      _ = _ := by ac_rfl

theorem simple_of_same {v b : Nat} (join : same v b)
    (simple : ∀ s t, s<t → orbit v s ≠ orbit v t) :
    ∀ s t, s<t → orbit b s ≠ orbit b t := by
  obtain ⟨p,q,e⟩ := join
  intro s t lt eq
  apply simple (q+s) (q+t) (by omega)
  rw [orbit_add,orbit_add,←e,←orbit_add,←orbit_add,Nat.add_comm p s,
    Nat.add_comm p t,orbit_add,orbit_add,eq]

end MCycle
