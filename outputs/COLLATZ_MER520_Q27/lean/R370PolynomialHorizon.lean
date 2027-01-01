import R370GeneralFrame

namespace R370PolynomialHorizon
open R370Multi R370GeneralState R370GeneralFrame
open R370PhysicalPrefix (Payload Valid)
open R370CycleIteration (maxL prob)
open R370OccupationBridge (totalRat)
open R370PotentialDrift

def cutoffM (s : State) (k : Nat) : Nat := (maxL+s.d+1)*k^2
def cutoffH (s : State) (k : Nat) : Nat := (cutoffM s k)^2
def horizon (s : State) (k : Nat) : Nat := cutoffH s k+k*(maxL+cutoffH s k+1)
def cost : ℚ := ((maxL:ℚ)+31921)/prob maxL

theorem cost_nonneg : 0≤cost := by
  unfold cost prob
  positivity

theorem cost_pays : (maxL:ℚ)+31921≤cost*prob maxL := by
  unfold cost
  have hp : 0<prob maxL := by unfold prob; positivity
  rw [div_mul_cancel₀ _ (ne_of_gt hp)]

theorem cutoff_ge (s : State) (k : Nat) (hk : 0<k) :
    maxL+s.d+1≤cutoffM s k := by
  unfold cutoffM
  have hpos : 0<k^2 := by positivity
  have h : 1≤k^2 := by omega
  simpa using Nat.mul_le_mul_left (maxL+s.d+1) h

theorem timeout_rate (s : State) (k : Nat) (hk : 0<k) :
    (11*(s.d:ℚ)+11*(k:ℚ)*maxL)/(cutoffM s k:ℚ)≤11/(k:ℚ) := by
  have hkq : (0:ℚ)<k := by exact_mod_cast hk
  have hm : 0<cutoffM s k := by
    have := cutoff_ge s k hk; omega
  have hmq : (0:ℚ)<cutoffM s k := by exact_mod_cast hm
  rw [div_le_div_iff₀ hmq hkq]
  unfold cutoffM
  push_cast
  have hk1 : (1:ℚ)≤k := by exact_mod_cast hk
  have hd : (0:ℚ)≤s.d := by positivity
  nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hk1) hkq.le)]

theorem polynomial_horizon_bound (s : State) (k : Nat) (hk : 0<k) :
    horizon s k≤(3*(maxL+s.d+1)^2+maxL+1)*k^5 := by
  unfold horizon cutoffH cutoffM
  have hk1 : 1≤k := hk
  have hk2 : k^4≤k^5 := by
    calc k^4=k^4*1 := by simp
         _≤k^4*k := Nat.mul_le_mul_left _ hk1
         _=k^5 := by ring
  have hp4 : 0<k^4 := by positivity
  have hp4' : 1≤k^4 := by omega
  have hk3 : k≤k^5 := by
    calc k=1*k := by simp
         _≤k^4*k := Nat.mul_le_mul_right _ hp4'
         _=k^5 := by ring
  let c := maxL+s.d+1
  change (c*k^2)^2+k*(maxL+(c*k^2)^2+1)≤(3*c^2+maxL+1)*k^5
  have hh := Nat.mul_le_mul_left (c^2) hk2
  have hhh := Nat.mul_le_mul_left (maxL+1) hk3
  nlinarith

theorem state_polynomial (s : State) (can : Canon s) (k n : Nat)
    (hk : 0<k) (hn : horizon s k≤n) :
    totalRat n (stateFail s)≤(2:ℚ)^n*((potentialSq s+31932+cost)/(k:ℚ)) := by
  let Q := potentialSq s+1
  let p : Payload := ⟨s,Q⟩
  have hx := potential_nonneg s
  have hp : Valid p := by
    refine ⟨can,?_,?_⟩
    · change 0≤potentialSq s+1; linarith
    · change potentialSq s≤(potentialSq s+1)^2
      nlinarith only [hx,sq_nonneg (potentialSq s)]
  have hh := cutoff_ge s k hk
  have h := general_word_defect maxL (cutoffM s k) (cutoffH s k) k n p hp cost
     (Nat.le_refl _) (by omega) (by change s.d≤_; omega) (by omega) (Nat.le_refl _) hk
     cost_nonneg cost_pays hn
  change totalRat n (stateFail s)≤(2:ℚ)^n*((Q+31920+cost)/(k:ℚ)+(11*(s.d:ℚ)+11*(k:ℚ)*maxL)/(cutoffM s k:ℚ)) at h
  have ht := timeout_rate s k hk
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (Q+31920+cost)/(k:ℚ)+11/(k:ℚ)=(potentialSq s+31932+cost)/(k:ℚ) := by
    unfold Q; ring
  rw [←he]
  exact add_le_add_left ht _

theorem frame_polynomial (F : Frame) (ok : F.valid) (k n : Nat)
    (hk : 0<k) (hn : horizon F.s k≤n) (v : Nat) :
    ((List.range (2^n)).map (frameFail F n v)).sum≤(2:ℚ)^n*((potentialSq F.s+31932+cost)/(k:ℚ)) :=
  (general_block_sum_le F ok n v).trans (state_polynomial F.s ok.2.2.2 k n hk hn)

end R370PolynomialHorizon
