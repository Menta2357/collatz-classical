import A1563Bridge
import A1563History

namespace A1563R38
open CollatzCharacterBridge.CoberturaInverted A1563Bridge A1563History
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- The two sources use exactly the second residue of the existing exterior.
private theorem safe6293 {i : Nat} (m : Nat) (h : i+6293=6144*m) : Safe i :=
  Or.inl ⟨Or.inr (by omega), by omega⟩
private theorem safe149 {i : Nat} (m : Nat) (h : i+149=6144*m) : Safe i :=
  Or.inl ⟨Or.inr (by omega), by omega⟩

private theorem transport {p q l m k d k' d' cost : Nat} {s s' : String}
    (pX : Path (X p) l m k d s) (pY : Path (Y p) q k' d' cost s')
    (tr : Transfer p) : Converges m → Converges k' := by
  intro hm
  have x := converges_shift (X p) l
  have y := converges_shift (Y p) q
  rw [pX.1] at x
  rw [pY.1] at y
  exact y.mpr (tr (x.mp hm))

def upLeft (t : Nat) := 115964116992*t-6293
theorem upLeftSafe (t : Nat) (ht : 0<t) : Safe (upLeft t) := by
  apply safe6293 (18874368*t)
  unfold upLeft
  omega
theorem upLeftX (t : Nat) (ht : 0<t) :
    Path (X (upLeft t)) 32 (3^16*t-1) 12 5737044461 "OOEEEOOEEEOOEOEOEEEEEOEEEOEEEEOO" := by
  have base : Path 347892332099 32 43046720 12 5737044461 "OOEEEOOEEEOOEOEOEEEEEOEEEOEEEEOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (upLeft (j+1))=347892332099+347892350976*j by unfold X upLeft; omega,
      show 3^16*(j+1)-1=43046720+43046721*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) j

theorem upLeftY (t : Nat) (ht : 0<t) :
    Path (Y (upLeft t)) 32 (3^17*t-7) 11 30909905 "OEEOOEEEEOEOEOEOEEOOOEEOEEEEEEEE" := by
  have base : Path 3131030988893 32 129140156 11 30909905 "OEEOOEEEEOEOEOEOEEOOOEEOEEEEEEEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (upLeft (j+1))=3131030988893+3131031158784*j by unfold Y upLeft; omega,
      show 3^17*(j+1)-7=129140156+129140163*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem upLeftMove (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^16*t-1) → Converges (3^17*t-7) :=
  transport (upLeftX t ht) (upLeftY t ht) (paid _ (upLeftSafe t ht))

def upRight (t : Nat) := 1610612736*t-149
theorem upRightSafe (t : Nat) (ht : 0<t) : Safe (upRight t) := by
  apply safe149 (262144*t)
  unfold upRight
  omega
theorem upRightX (t : Nat) (ht : 0<t) :
    Path (X (upRight t)) 29 (3^17*t-7) 15 2627167231 "OOEEEOOEEEOEEOOEEOEOOEOOEOOEO" := by
  have base : Path 4831837763 29 129140156 15 2627167231 "OOEEEOOEEEOEEOOEEOEOOEOOEOOEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (upRight (j+1))=4831837763+4831838208*j by unfold X upRight; omega,
      show 3^17*(j+1)-7=129140156+129140163*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) j

theorem upRightY (t : Nat) (ht : 0<t) :
    Path (Y (upRight t)) 29 (3^17*t-1) 13 5845204057 "OEEOOEEEEOEEOEOEEEOEEEEOOOOOO" := by
  have base : Path 43486539869 29 129140162 13 5845204057 "OEEOOEEEEOEEOEOEEEOEEEEOOOOOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (upRight (j+1))=43486539869+43486543872*j by unfold Y upRight; omega,
      show 3^17*(j+1)-1=129140162+129140163*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) j

theorem upRightMove (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^17*t-7) → Converges (3^17*t-1) :=
  transport (upRightX t ht) (upRightY t ht) (paid _ (upRightSafe t ht))

/-- One oriented step. No transfer from the excised row is used. -/
theorem step (s : Sources) (n d : Nat) (hn : 16 ≤ n) (hd : 0 < d) :
    Converges (3^n*d-1) → Converges (3^(n+1)*d-1) := by
  let t := 3^(n-16)*d
  have ht : 0<t := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have e : 3^16*t=3^n*d := by
    unfold t
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 16+(n-16)=n by omega]
  have f : 3^17*t=3^(n+1)*d := by
    unfold t
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 17+(n-16)=n+1 by omega]
  rw [← e, ← f]
  exact fun h => upRightMove s t ht (upLeftMove s t ht h)

/-- The induction is on the prescribed finite number of steps. -/
theorem iterate (s : Sources) (n d m : Nat) (hn : 16≤n) (hd : 0<d) :
    Converges (3^n*d-1) → Converges (3^(n+m)*d-1) := by
  induction m with
  | zero => exact fun h => h
  | succ m ih => exact fun h => step s (n+m) d (by omega) hd (ih h)

theorem fourteen (rem : Exterior) (r d : Nat) (hr : 38≤r) (hd : 0<d) :
    Converges (3^(r-14)*d-1) → Converges (3^r*d-1) := by
  have h := iterate (sources rem) (r-14) d 14 (by omega) hd
  rw [show r-14+14=r by omega] at h
  exact h

/-- Same two original arms and clocks as the parent, including both costs. -/
theorem books (t r d : Nat) (hr : 38≤r) (hd : 0<d) (hw : w t+1=2^r*d) :
    Base0Direct27.Book (X (seed t)) (69+r) (3^(r-14)*d-1)
      (45+(17+(r-38))) (xCost r) ∧
    Base0Direct27.Book (Y (seed t)) (69+r) (3^r*d-1) (36+r) (yCost r) :=
  ⟨originalX t r d hr hd hw, originalY t r d hd hw⟩

theorem transferFamily (rem : Exterior) (t r d : Nat)
    (hr : 38≤r) (hd : 0<d) (hw : w t+1=2^r*d) : Transfer (seed t) := by
  obtain ⟨left,right⟩ := books t r d hr hd hw
  intro hx
  have lft := converges_shift (X (seed t)) (69+r)
  have rgt := converges_shift (Y (seed t)) (69+r)
  rw [left.1] at lft
  rw [right.1] at rgt
  exact rgt.mp (fourteen rem r d hr hd (lft.mpr hx))

/-- Whole producer j0=2048*t at depth at least 38. No second-clock guard. -/
def Hit (i : Nat) : Prop :=
  ∃ t : Nat, i=seed t ∧ 2^38 ∣ w t+1

def Outside38 : Prop :=
  ∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → i%256≠205 →
    i%512≠343 → ¬Hit i → Transfer i

theorem support {i : Nat} (h : Hit i) : i%2048=1563 := by
  obtain ⟨t,rfl,_⟩ := h
  unfold seed
  omega

theorem exterior (rem : Outside38) : Exterior :=
  fun i a b c d e f => rem i a b c d e (fun hit => f (support hit))

theorem paid (rem : Outside38) {i : Nat} (h : Hit i) : Transfer i := by
  obtain ⟨t,rfl,d,eq⟩ := h
  have hd : 0<d := by simp only [Nat.reducePow] at eq; omega
  exact transferFamily (exterior rem) t 38 d (by decide) hd eq

theorem restore (rem : Outside38) : CollatzResidualBase0Rank0A11855.Remaining0 := by
  intro i a b c d e
  by_cases h : Hit i
  · exact paid rem h
  · exact rem i a b c d e h

theorem hitWitness : Hit (seed 60148311707) :=
  ⟨_,rfl,by decide +kernel⟩

end A1563R38
