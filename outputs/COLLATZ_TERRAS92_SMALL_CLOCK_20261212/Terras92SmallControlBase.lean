import Terras92Bounded2300

namespace Terras92SmallControlBase

open TerrasClock

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

structure CoeffState where
  x : Nat
  p : Nat
  q : Nat
  clock : Nat

def initial (N : Nat) : CoeffState := ⟨N, 1, 1, 0⟩

def next (s : CoeffState) : CoeffState :=
  let odd := s.x % 2 = 1
  ⟨shortcut s.x, (if odd then 3 * s.p else s.p), 2 * s.q, s.clock + 1⟩

def Tracks (N : Nat) (s : CoeffState) : Prop :=
  s.x = orbit N s.clock ∧
    s.p = 3 ^ oddCount N s.clock ∧ s.q = 2 ^ s.clock

theorem initialTracks (N : Nat) : Tracks N (initial N) := by
  simp [Tracks, initial, orbit, oddCount]

theorem nextTracks {N : Nat} {s : CoeffState} (tracks : Tracks N s) :
    Tracks N (next s) := by
  rcases tracks with ⟨xtrack, ptrack, qtrack⟩
  by_cases odd : s.x % 2 = 1
  · have orbitOdd : orbit N s.clock % 2 = 1 := by rw [← xtrack]; exact odd
    refine ⟨?_, ?_, ?_⟩
    · simp [next, orbit_succ, xtrack]
    · simp only [next, odd, if_pos]
      rw [ptrack]
      simp only [oddCount, orbitOdd, if_pos, Nat.pow_succ]
      ac_rfl
    · simp only [next]
      rw [qtrack, Nat.pow_succ]
      ac_rfl
  · have orbitNotOdd : ¬ orbit N s.clock % 2 = 1 := by rwa [← xtrack]
    refine ⟨?_, ?_, ?_⟩
    · simp [next, orbit_succ, xtrack]
    · simp only [next, odd, if_neg]
      rw [ptrack]
      simp [oddCount, orbitNotOdd]
    · simp only [next]
      rw [qtrack, Nat.pow_succ]
      ac_rfl

def crosses (s : CoeffState) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let t := next s
      decide (t.p < t.q) || crosses t fuel

theorem crossesSound {N : Nat} {s : CoeffState} {fuel : Nat}
    (tracks : Tracks N s) (checked : crosses s fuel = true) :
    ∃ τ, s.clock < τ ∧ τ ≤ s.clock + fuel ∧
      3 ^ oddCount N τ < 2 ^ τ := by
  induction fuel generalizing s with
  | zero => simp [crosses] at checked
  | succ fuel ih =>
      let t := next s
      have tTracks : Tracks N t := nextTracks tracks
      by_cases crossing : t.p < t.q
      · refine ⟨t.clock, ?_, ?_, ?_⟩
        · dsimp only [t, next]
          omega
        · dsimp only [t, next]
          omega
        · rw [← tTracks.2.1, ← tTracks.2.2]
          exact crossing
      · have tail : crosses t fuel = true := by
          simpa only [crosses, t, crossing, decide_false, Bool.false_or] using checked
        obtain ⟨τ, after, before, strict⟩ := ih tTracks tail
        refine ⟨τ, ?_, ?_, strict⟩
        · dsimp only [t, next] at after
          omega
        · dsimp only [t, next] at before
          omega

def crossesN (N : Nat) : Bool := crosses (initial N) 135

theorem crossesNSound {N : Nat} (checked : crossesN N = true) :
    ∃ τ, 1 ≤ τ ∧ τ ≤ 135 ∧ 3 ^ oddCount N τ < 2 ^ τ := by
  obtain ⟨τ, positive, bounded, strict⟩ := crossesSound (initialTracks N) checked
  exact ⟨τ, by simpa [initial] using positive,
    by simpa [initial] using bounded, strict⟩

def checkBlock (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => crossesN start && checkBlock (start + 1) count

theorem checkBlockAt {start count N : Nat} (checked : checkBlock start count = true)
    (lower : start ≤ N) (upper : N < start + count) : crossesN N = true := by
  induction count generalizing start N with
  | zero => omega
  | succ count ih =>
      have both : crossesN start = true ∧ checkBlock (start + 1) count = true := by
        simpa only [checkBlock, Bool.and_eq_true] using checked
      by_cases here : N = start
      · simpa only [here] using both.1
      · exact ih both.2 (by omega) (by omega)

end Terras92SmallControlBase

#print axioms Terras92SmallControlBase.crossesNSound
#print axioms Terras92SmallControlBase.checkBlockAt
