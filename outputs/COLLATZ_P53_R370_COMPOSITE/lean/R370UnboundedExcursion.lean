import R370OccupationBridge

namespace R370UnboundedExcursion
open R370Multi (State child)
open R370PhysicalMajorant (child_height second_le)
open R370JumpGreen (step)
open R370PotentialDrift
open R370PotentialTree (stepQ E interior)
open R370OccupationBridge (uniform_telescope)
open R370RationalMajorant (r)

def step0 (s : State) (b : Bool) : State :=
  if 0<s.d then child s b.toNat else s

def qstep0 (s : State) (b : Bool) (Q : ℚ) : ℚ :=
  if 0<s.d then renewQ s b.toNat Q else Q

theorem child_height_le (s : State) (b : Bool) : (child s b.toNat).d≤s.d+1 := by
  rw [child_height]
  have h := second_le s b.toNat
  split <;> omega

theorem step0_height_le (s : State) (b : Bool) : (step0 s b).d≤s.d+1 := by
  unfold step0
  split
  · exact child_height_le s b
  · omega

theorem same_step (M : Nat) (s : State) (b : Bool) (h : s.d<M) :
    step M s b=step0 s b := by
  by_cases hd : 0<s.d
  · rw [R370JumpGreen.interior_step _ _ _ hd h,step0,if_pos hd]
  · unfold step step0
    simp [hd]

theorem same_qstep (M : Nat) (s : State) (b : Bool) (Q : ℚ) (h : s.d<M) :
    stepQ M s b Q=qstep0 s b Q := by
  unfold stepQ interior qstep0
  simp [h]

def E0 : Nat → State → ℚ → ℚ
  | 0,_,Q => Q
  | n+1,s,Q =>
      (E0 n (step0 s false) (qstep0 s false Q) +
       E0 n (step0 s true) (qstep0 s true Q))/2

theorem fence_irrelevant (M n : Nat) (s : State) (Q : ℚ) (h : s.d+n<M) :
    E M n s Q=E0 n s Q := by
  induction n generalizing s Q with
  | zero => rfl
  | succ n ih =>
    have hh : s.d<M := by omega
    rw [E,E0,same_step M s false hh,same_step M s true hh,
             same_qstep M s false Q hh,same_qstep M s true Q hh]
    have h0 := step0_height_le s false
    have h1 := step0_height_le s true
    rw [ih _ _ (by omega),ih _ _ (by omega)]

theorem excursion_bound (n : Nat) (s : State) (Q : ℚ)
    (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    E0 n s Q≤Q+31920 := by
  let M := s.d+n+1
  rw [←fence_irrelevant M n s Q (by unfold M; omega)]
  exact uniform_telescope M n s Q (by unfold M; omega) hq hc

-- A positive return: force the first step, then freeze on first d=0.
-- n counts the remaining steps after the first one.
def positiveE (n : Nat) (s : State) (Q : ℚ) : ℚ :=
  (E0 n (child s 0) (renewQ s 0 Q) + E0 n (child s 1) (renewQ s 1 Q))/2

theorem positive_return_bound (n : Nat) (s : State) (Q : ℚ)
    (hd : s.d=0) (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    positiveE n s Q≤ (99:ℚ)/100*Q+31921 := by
  have h0 := cert_renew s 0 (by decide) Q hq hc
  have h1 := cert_renew s 1 (by decide) Q hq hc
  have t0 := excursion_bound n (child s 0) (renewQ s 0 Q) h0.1 h0.2
  have t1 := excursion_bound n (child s 1) (renewQ s 1 Q) h1.1 h1.2
  have hm := mean_renew s Q hq
  have hw : weight s=1 := by simp [weight,hd]
  rw [hw] at hm
  unfold positiveE
  linarith

open R370FiniteWalk (Word)
open R370PotentialTree (finalQ)
open R370OccupationBridge (totalRat E_scaled)

def finish0 : State → Word → State
  | s,[] => s
  | s,b::w => finish0 (step0 s b) w

def finalQ0 : State → ℚ → Word → ℚ
  | _,Q,[] => Q
  | s,Q,b::w => finalQ0 (step0 s b) (qstep0 s b Q) w

theorem finish_fence (M : Nat) (s : State) (w : Word) (h : s.d+w.length<M) :
    R370JumpGreen.finish M s w=finish0 s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    have hh : s.d<M := by simp at h; omega
    rw [R370JumpGreen.finish,finish0,same_step M s b hh]
    have hb := step0_height_le s b
    apply ih
    simp at h; omega

theorem Q_fence (M : Nat) (s : State) (Q : ℚ) (w : Word) (h : s.d+w.length<M) :
    finalQ M s Q w=finalQ0 s Q w := by
  induction w generalizing s Q with
  | nil => rfl
  | cons b w ih =>
    have hh : s.d<M := by simp at h; omega
    rw [finalQ,finalQ0,same_step M s b hh,same_qstep M s b Q hh]
    have hb := step0_height_le s b
    apply ih
    simp at h; omega

theorem Q0_cert (s : State) (Q : ℚ) (w : Word)
    (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    0≤finalQ0 s Q w ∧ potentialSq (finish0 s w)≤(finalQ0 s Q w)^2 := by
  let M := s.d+w.length+1
  have hh : s.d+w.length<M := by unfold M; omega
  rw [←finish_fence M s w hh,←Q_fence M s Q w hh]
  exact R370PotentialTree.finalQ_cert M s Q w hq hc

theorem E0_scaled (n : Nat) (s : State) (Q : ℚ) :
    E0 n s Q*(2:ℚ)^n=totalRat n (finalQ0 s Q) := by
  induction n generalizing s Q with
  | zero => simp [E0,totalRat,R370FiniteWalk.words,finalQ0]
  | succ n ih =>
    rw [E0,R370OccupationBridge.rat_branches,pow_succ]
    simp only [finalQ0]
    rw [←ih (step0 s false) (qstep0 s false Q),←ih (step0 s true) (qstep0 s true Q)]
    ring

theorem excursion_total (n : Nat) (s : State) (Q : ℚ)
    (hq : 0≤Q) (hc : potentialSq s≤Q^2) :
    totalRat n (finalQ0 s Q)≤(Q+31920)*(2:ℚ)^n := by
  rw [←E0_scaled]
  exact mul_le_mul_of_nonneg_right (excursion_bound n s Q hq hc) (by positivity)

end R370UnboundedExcursion
