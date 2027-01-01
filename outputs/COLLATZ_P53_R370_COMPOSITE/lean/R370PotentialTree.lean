import R370PotentialDrift
import R370RationalTelescope

namespace R370PotentialTree
open R370Multi (State child)
open R370PotentialDrift
open R370JumpGreen (step finish)
open R370FiniteWalk (Word words word_count total)

def interior (M : Nat) (s : State) : Prop := 0<s.d ∧ s.d<M
instance (M : Nat) (s : State) : Decidable (interior M s) := by unfold interior; infer_instance

def costAt (M : Nat) (s : State) : ℚ := if interior M s then weight s else 0
def stepQ (M : Nat) (s : State) (b : Bool) (Q : ℚ) : ℚ :=
  if interior M s then renewQ s b.toNat Q else Q

theorem stepQ_nonneg (M : Nat) (s : State) (b : Bool) (Q : ℚ)
    (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    0≤stepQ M s b Q ∧ potentialSq (step M s b)≤(stepQ M s b Q)^2 := by
  by_cases h : interior M s
  · rw [stepQ,if_pos h,R370JumpGreen.interior_step _ _ _ h.1 h.2]
    exact cert_renew s b.toNat (by cases b <;> decide) Q hq hc
  · unfold stepQ step interior
    unfold interior at h
    rw [if_neg h,if_neg h]
    exact ⟨hq,hc⟩

theorem stepQ_mean (M : Nat) (s : State) (Q : ℚ) (hq : 0≤Q) :
    (stepQ M s false Q + stepQ M s true Q)/2 ≤ Q+costAt M s := by
  by_cases h : interior M s
  · simp only [stepQ,costAt,if_pos h,Bool.toNat_false,Bool.toNat_true]
    have hm := mean_renew s Q hq
    linarith
  · simp only [stepQ,costAt,if_neg h]
    ring_nf
    rfl

def finalQ (M : Nat) : State → ℚ → Word → ℚ
  | _, Q, [] => Q
  | s,Q,b::w => finalQ M (step M s b) (stepQ M s b Q) w

theorem finalQ_cert (M : Nat) (s : State) (Q : ℚ) (w : Word)
    (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    0≤finalQ M s Q w ∧ potentialSq (finish M s w)≤(finalQ M s Q w)^2 := by
  induction w generalizing s Q with
  | nil => exact ⟨hq,hc⟩
  | cons b w ih =>
    have h := stepQ_nonneg M s b Q hq hc
    exact ih _ _ h.1 h.2

-- Expectations are finite binary recurrences, not infinite measures.
def E (M : Nat) : Nat → State → ℚ → ℚ
  | 0,_,Q => Q
  | n+1,s,Q => (E M n (step M s false) (stepQ M s false Q) +
                 E M n (step M s true) (stepQ M s true Q))/2

def C (M : Nat) : Nat → State → ℚ
  | 0,_ => 0
  | n+1,s => costAt M s+(C M n (step M s false)+C M n (step M s true))/2

theorem finite_telescope (M n : Nat) (s : State) (Q : ℚ)
    (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    E M n s Q≤Q+C M n s := by
  induction n generalizing s Q with
  | zero => simp [E,C]
  | succ n ih =>
    have h0 := stepQ_nonneg M s false Q hq hc
    have h1 := stepQ_nonneg M s true Q hq hc
    have t0 := ih _ _ h0.1 h0.2
    have t1 := ih _ _ h1.1 h1.2
    have hm := stepQ_mean M s Q hq
    simp only [E,C]
    linarith

end R370PotentialTree
