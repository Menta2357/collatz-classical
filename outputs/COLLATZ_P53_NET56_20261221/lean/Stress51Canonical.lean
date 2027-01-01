import P53Bridge73
namespace NexoStress51Canonical
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
def a (s : Nat) := 18483+32768*s
def b (s : Nat) := 1233+2187*s

theorem x (s : Nat) : Path (X (a s)) 15 (X (b s)) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 55451 15 3701 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a s) = 55451+98304*s by unfold X a; omega,
      show X (b s) = 3701+6561*s by unfold X b; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) s

theorem y (s : Nat) : Path (Y (a s)) 15 (Y (b s)) 7 88441 "OEEEEOOEEEOOOEO" := by
  have book : Path 499061 15 33311 7 88441 "OEEEEOOEEEOOOEO" := by unfold Path; decide +kernel
  rw [show Y (a s) = 499061+884736*s by unfold Y a; omega,
      show Y (b s) = 33311+59049*s by unfold Y b; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) s

theorem transfer (s : Nat) : Transfer (a s) ↔ Transfer (b s) := by
  unfold Transfer
  have hx := converges_shift (X (a s)) 15
  have hy := converges_shift (Y (a s)) 15
  rw [(x s).1] at hx
  rw [(y s).1] at hy
  rw [← hx, ← hy]

theorem rankA (s : Nat) : AutoRank.wt P53Balance.weights522 (a s) = 1 :=
  Nat.le_antisymm
    (Nat.le_trans (AutoRank.upper P53Balance.weights522 18483 32768 s) (by decide +kernel))
    (AutoRank.baseBound _ _)

theorem weightDichotomy (ss : List AutoRank.Sector) (j : Nat)
    (hs : ∀ p ∈ ss, p.w=1 ∨ 3≤p.w) : AutoRank.wt ss j=1 ∨ 3≤AutoRank.wt ss j := by
  induction ss with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    have hp := hs p (by simp)
    have hps := ih (fun q hq => hs q (by simp [hq]))
    unfold AutoRank.wt at hps ⊢
    rw [AutoRank.bound]
    split
    · rcases hp with he|hl
      · rcases hps with h|h
        · exact Or.inl (by rw [he,h]; simp)
        · exact Or.inr (Nat.le_trans h (Nat.le_max_right _ _))
      · exact Or.inr (Nat.le_trans hl (Nat.le_max_left _ _))
    · rcases hps with h|h
      · exact Or.inl (by rw [h]; simp)
      · exact Or.inr (Nat.le_trans h (Nat.le_max_right _ _))

theorem exactPrice (s : Nat) :
    P53Balance.NewDown (a s) (b s) ↔ AutoRank.wt P53Balance.weights522 (b s)=1 := by
  unfold P53Balance.NewDown P53Balance.newRank AutoRank.rank
  rw [rankA, Nat.one_mul]
  constructor
  · intro price
    have chk : P53Balance.weights522.all (fun p => decide (p.w=1 ∨ 3≤p.w)) = true := by decide +kernel
    rcases weightDichotomy P53Balance.weights522 (b s)
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp chk p hp)) with h|h
    · exact h
    · have hmul := Nat.mul_le_mul_right (2*b s+1) h
      unfold a b at price hmul
      omega
  · intro h
    rw [h,Nat.one_mul]
    unfold a b
    omega
end NexoStress51Canonical
