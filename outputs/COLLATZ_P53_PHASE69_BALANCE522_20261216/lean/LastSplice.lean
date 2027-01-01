import TerrasClock

namespace P53Local345
open TerrasClock
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Linear coefficient on a fixed parity prefix. -/
def slope (x d : Nat) : Nat → Nat
  | 0 => d
  | k+1 => if orbit x k % 2 = 1 then 3*(slope x d k/2) else slope x d k/2

def legal (x d : Nat) : Nat → Bool
  | 0 => true
  | k+1 => legal x d k && decide (slope x d k % 2 = 0)

theorem forward {x d k : Nat} (ok : legal x d k = true) (t : Nat) :
    orbit (x+d*t) k = orbit x k + slope x d k * t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [legal, Bool.and_eq_true, decide_eq_true_eq] at ok
    have dd : slope x d k * t = 2*((slope x d k/2)*t) := by
      rw [← Nat.mul_assoc 2, show 2*(slope x d k/2) = slope x d k by omega]
    rw [orbit_succ, ih ok.1, dd, slope, orbit_succ]
    unfold shortcut
    by_cases h : orbit x k % 2 = 1
    · rw [if_pos (by omega),if_pos h,if_pos h,Nat.mul_assoc 3 (slope x d k/2) t]
      omega
    · rw [if_neg (by omega),if_neg h,if_neg h]
      omega

/-- Every Y(j) is 20 mod 27. Its entire forward orbit avoids 0 mod 3. -/
private theorem notThree {y : Nat} (hy : y%27=20) (k : Nat) : orbit y k % 3 ≠ 0 := by
  induction k with
  | zero => rw [orbit]; omega
  | succ k ih => rw [orbit_succ]; unfold shortcut; split <;> omega

/-- An upper envelope on *every* clock of length at most m. -/
theorem envelope (y k m : Nat) (km : k ≤ m) :
    2^m*(orbit y k+1) ≤ 3^m*(y+1) := by
  induction m generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    simp [orbit]
  | succ m ih =>
    have step : ∀ x, 2*(shortcut x+1) ≤ 3*(x+1) := by
      intro x
      unfold shortcut
      split <;> omega
    have prev : 2*(orbit y k+1) ≤ 3*(orbit y (k-1)+1) := by
      cases k with
      | zero => simp [orbit]; omega
      | succ k => exact step (orbit y k)
    calc
      _ = 2^m*(2*(orbit y k+1)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 2^m*(3*(orbit y (k-1)+1)) := Nat.mul_le_mul_left _ prev
      _ = 3*(2^m*(orbit y (k-1)+1)) := Nat.mul_left_comm _ _ _
      _ ≤ 3*(3^m*(y+1)) := Nat.mul_le_mul_left _ (ih _ (by omega))
      _ = _ := by rw [Nat.pow_succ',Nat.mul_assoc]

/-- At the candidate clock zero, either the class is wrong or the source
    is at least the threshold a+b*t. -/
def atZero (a b v d : Nat) : Bool :=
  decide (d%27=0) && (decide (v%27≠20) || (decide (a≤v) && decide (b≤d)))

private theorem rejectZero {a b v d t y : Nat} (hy : y%27=20)
    (lt : y < a+b*t) (test : atZero a b v d = true) : y ≠ v+d*t := by
  simp only [atZero,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨modD,miss | le⟩ := test
  · intro eq
    have h : (d*t)%27=0 := by rw [Nat.mul_mod,modD]; simp
    rw [eq,Nat.add_mod,h,Nat.add_zero,Nat.mod_mod] at hy
    exact miss hy
  · have := Nat.mul_le_mul_right t le.2
    omega

/-- This subtree cannot start at any smaller Y, even at the last clock. -/
def prune (a b m v d : Nat) : Bool :=
  decide (v%3=0) ||
  (decide (3^m*(a+1) ≤ 2^m*(v+1)) && decide (3^m*b ≤ 2^m*d))

private theorem pruneSound {a b m v d t y : Nat} (hy : y%27=20)
    (lt : y < a+b*t) (dv : d%27=0) (test : prune a b m v d = true)
    (k : Nat) (km : k≤m) : orbit y k ≠ v+d*t := by
  intro eq
  simp only [prune,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with hz | ⟨h0,h1⟩
  · have h : (d*t)%3=0 := by rw [Nat.mul_mod,show d%3=0 by omega]; simp
    have no := notThree hy k
    rw [eq,Nat.add_mod,h,hz] at no
    omega
  · have hh := Nat.add_le_add h0 (Nat.mul_le_mul_right t h1)
    rw [Nat.mul_assoc (3^m) b, Nat.mul_assoc (2^m) d, ← Nat.mul_add, ← Nat.mul_add] at hh
    have up := envelope y k m km
    rw [eq,show v+d*t+1=v+1+d*t by omega] at up
    have lo := Nat.mul_lt_mul_of_pos_left (show y+1 < a+1+b*t by omega) (show 0<3^m by exact Nat.pow_pos (by omega))
    exact Nat.not_lt_of_ge (Nat.le_trans hh up) lo

/-- Reverse every possible shortcut step, without choosing a source or
    synchronizing the clocks. No assumptions on admissibility of the source. -/
def screen (a b : Nat) : Nat → Nat → Nat → Bool
  | 0,v,d => atZero a b v d
  | m+1,v,d =>
    atZero a b v d &&
    (prune a b (m+1) v d ||
      (screen a b m (2*v) (2*d) &&
        (decide (v%3≠2) || screen a b m ((2*v-1)/3) (2*d/3))))

theorem screenSound {a b t y : Nat} (hy : y%27=20) (lt : y<a+b*t)
    {m v d : Nat} (ok : screen a b m v d = true)
    (k : Nat) (km : k≤m) : orbit y k ≠ v+d*t := by
  induction m generalizing v d k with
  | zero =>
    have : k=0 := by omega
    subst k
    exact rejectZero hy lt ok
  | succ m ih =>
    rw [screen,Bool.and_eq_true,Bool.or_eq_true] at ok
    obtain ⟨cur,cut | go⟩ := ok
    · have dv := cur
      rw [atZero,Bool.and_eq_true,decide_eq_true_eq] at dv
      exact pruneSound hy lt dv.1 cut k km
    cases k with
    | zero => exact rejectZero hy lt cur
    | succ k =>
      rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at go
      rw [atZero,Bool.and_eq_true,decide_eq_true_eq] at cur
      have mul : 3*((2*d/3)*t) = 2*(d*t) := by
        rw [← Nat.mul_assoc 3,show 3*(2*d/3)=2*d by omega,Nat.mul_assoc]
      intro hit
      rw [orbit_succ] at hit
      unfold shortcut at hit
      split at hit
      · have hv : v%3=2 := by omega
        have odd := go.2.resolve_left (fun hn => hn hv)
        exact ih odd k (by omega) (by omega)
      · apply ih go.1 k (by omega)
        rw [Nat.mul_assoc]
        omega

end P53Local345
