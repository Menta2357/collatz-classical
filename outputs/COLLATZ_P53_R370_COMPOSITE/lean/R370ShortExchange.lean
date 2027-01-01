import Phase85UnweightedCore
import R370Direct64Classes

namespace R370ShortExchange
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open R370Direct64Classes (Exact)

def W (z : Nat) := 9*z+2
def F (z : Nat) := 55*z-2
def Depth (k z : Nat) : Prop := 1 ≤ k ∧ 0 < z ∧ Exact (6*k-1) (F z)

def Swap (x y t z : Nat) : Prop :=
  orbit x t = W z ∧ orbit y t = z

def First (x y t : Nat) : Prop :=
  orbit x t = orbit y t ∧ ∀ s, s < t → orbit x s ≠ orbit y s

theorem firstOfBefore (x y t : Nat) (hit : orbit x t = orbit y t)
    (last : orbit x (t-1) ≠ orbit y (t-1)) : First x y t := by
  refine ⟨hit, ?_⟩
  intro s lt eq
  apply last
  rw [show t-1=s+(t-1-s) by omega, orbit_add, orbit_add, eq]

-- Composing physical equality does not reverse a directional transfer.
theorem Swap.prepend {x y t z m : Nat} (sw : Swap x y t z) (pos : 0 < m)
    (tail : First z (W z) m) : First x y (t+m) := by
  apply firstOfBefore
  · rw [orbit_add, orbit_add, sw.1, sw.2, tail.1]
  · rw [show t+m-1=t+(m-1) by omega, orbit_add, orbit_add, sw.1, sw.2]
    exact Ne.symm (tail.2 _ (by omega))

theorem transferOfHit {i t : Nat} (hit : orbit (X i) t = orbit (Y i) t) :
    Transfer i := by
  intro hx
  have conv := (converges_shift (X i) t).mpr hx
  rw [hit] at conv
  exact (converges_shift (Y i) t).mp conv

private def wp (p : Prog) : Prog := ⟨W p.a, 9*p.d⟩

private theorem wp_at (p : Prog) (h : Nat) : (wp p).at h = W (p.at h) := by
  simp only [wp, W, Prog.at, Nat.mul_add, ←Nat.mul_assoc]
  omega

private theorem swapOfTrace (p q : Prog) (t : Nat)
    (a : meet p t (wp q) 0 = true) (b : meet (wp p) t q 0 = true)
    (h : Nat) : Swap (p.at h) (W (p.at h)) t (q.at h) := by
  constructor
  · simpa only [wp_at] using meet_sound _ _ _ _ a h
  · simpa only [wp_at] using meet_sound _ _ _ _ b h

private theorem hitOfTrace (p q : Prog) (t : Nat)
    (a : meet p t q 0 = true) (b : meet (wp p) t q 0 = true)
    (h : Nat) : orbit (p.at h) t = q.at h ∧ orbit (W (p.at h)) t = q.at h := by
  exact ⟨meet_sound _ _ _ _ a h, by simpa only [wp_at] using meet_sound _ _ _ _ b h⟩

theorem swap14 (h : Nat) : Swap (14+64*h) (W (14+64*h)) 6 (2+9*h) :=
  swapOfTrace ⟨14,64⟩ ⟨2,9⟩ 6 (by decide +kernel) (by decide +kernel) h

theorem swap94 (h : Nat) : Swap (94+128*h) (W (94+128*h)) 7 (20+27*h) :=
  swapOfTrace ⟨94,128⟩ ⟨20,27⟩ 7 (by decide +kernel) (by decide +kernel) h

theorem swap123 (h : Nat) : Swap (123+128*h) (W (123+128*h)) 7 (26+27*h) :=
  swapOfTrace ⟨123,128⟩ ⟨26,27⟩ 7 (by decide +kernel) (by decide +kernel) h

theorem hit46 (h : Nat) :
    orbit (46+64*h) 6 = 20+27*h ∧ orbit (W (46+64*h)) 6 = 20+27*h :=
  hitOfTrace ⟨46,64⟩ ⟨20,27⟩ 6 (by decide +kernel) (by decide +kernel) h

theorem hit30 (h : Nat) :
    orbit (30+128*h) 7 = 20+81*h ∧ orbit (W (30+128*h)) 7 = 20+81*h :=
  hitOfTrace ⟨30,128⟩ ⟨20,81⟩ 7 (by decide +kernel) (by decide +kernel) h

theorem hit59 (h : Nat) :
    orbit (59+128*h) 7 = 38+81*h ∧ orbit (W (59+128*h)) 7 = 38+81*h :=
  hitOfTrace ⟨59,128⟩ ⟨38,81⟩ 7 (by decide +kernel) (by decide +kernel) h

theorem first46 (h : Nat) : First (46+64*h) (W (46+64*h)) 6 := by
  apply firstOfBefore _ _ _ ((hit46 h).1.trans (hit46 h).2.symm)
  have x : orbit (46+64*h) 5 = 40+54*h :=
    meet_sound ⟨46,64⟩ 5 ⟨40,54⟩ 0 (by decide +kernel) h
  have y : orbit (W (46+64*h)) 5 = 13+18*h := by
    have q := meet_sound (wp ⟨46,64⟩) 5 ⟨13,18⟩ 0 (by decide +kernel) h
    rw [wp_at] at q
    exact q
  change orbit _ 5 ≠ orbit _ 5
  rw [x,y]
  omega

theorem scale (h : Nat) : 2^6*F (2+9*h) = 9*F (14+64*h) := by
  unfold F
  omega

theorem descend (k h : Nat) (hk : 1 ≤ k) :
    Depth (k+1) (14+64*h) ↔ Depth k (2+9*h) := by
  unfold Depth
  rw [and_iff_right (by omega : 1 ≤ k+1), and_iff_right (by omega : 0 < 14+64*h),
      and_iff_right hk, and_iff_right (by omega : 0 < 2+9*h),
      show 6*(k+1)-1=6+(6*k-1) by omega,
      ←R370Direct64Classes.oddScale _ 9 (F (14+64*h)) (by decide),
      ←scale, R370Direct64Classes.shift]

theorem shortFirst (k z : Nat) (h : Depth k z) : First z (W z) (6*k) := by
  induction k generalizing z with
  | zero => exact (Nat.not_succ_le_zero _ h.1).elim
  | succ k ih =>
    have pos := h.2.1
    by_cases zero : k=0
    · subst k
      have ex : 32 ∣ 55*z-2 ∧ ¬64 ∣ 55*z-2 := h.2.2
      have eq : z = 46+64*(z/64) := by omega
      exact eq.symm ▸ first46 (z/64)
    · have dv : 64 ∣ 55*z-2 :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 6 ≤ 6*(k+1)-1)) h.2.2.1
      have eq : z = 14+64*(z/64) := by omega
      have d := (descend k (z/64) (by omega)).mp (by rw [←eq]; exact h)
      have m := (swap14 (z/64)).prepend (by omega : 0 < 6*k) (ih _ d)
      rw [←eq, ←show 6*(k+1)=6+6*k by omega] at m
      exact m

end R370ShortExchange
