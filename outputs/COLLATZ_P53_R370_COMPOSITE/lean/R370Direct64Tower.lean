import R370ReverseM5ApJDirect64
import R370Direct64Classes

namespace R370Direct64Tower
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open R370ReverseM5ApJDirect64 (cylinder xHit yHit)
open R370Direct64Classes (Exact)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def H : Nat := 18396712528610551909
def Q : Nat := 6256018798850549895
def F (i : Nat) := Q+H*i
def swap : Prog := ⟨3689476962822127493,2^64⟩
def next : Prog := ⟨10006656585008691,3^35⟩
def D (k i : Nat) : Prop := 1≤k ∧ Exact (64*k-1) (F i)

theorem oneCylinder (k : Nat) (hk : 1≤k) :
    ∃ r, r<2^(64*k) ∧ ∀ i, D k i ↔ i%2^(64*k)=r := by
  obtain ⟨r,lt,hit⟩ := R370Direct64Classes.oneClass Q H (64*k-1) (by decide)
  rw [show 64*k-1+1=64*k by omega] at lt hit
  exact ⟨r,lt,fun i => ⟨fun h => (hit i).mp h.2,fun e => ⟨hk,(hit i).mpr e⟩⟩⟩

theorem disjoint {k l i : Nat} (a : D k i) (b : D l i) : k=l := by
  have E := R370Direct64Classes.unique a.2 b.2
  have := a.1
  have := b.1
  omega

theorem firstClass (i : Nat) : D 1 i ↔ i%2^64=12912848999676903301 := by
  have h : Exact 63 (Q+H*12912848999676903301) := by unfold Exact; decide +kernel
  have g := R370Direct64Classes.exactClass Q H 63 _ i (by decide) h
  exact ⟨fun a => g.mp a.2,fun e => ⟨by decide,g.mpr e⟩⟩

theorem S2 (h : Nat) :
    orbit (X (swap.at h)) 64=Y (next.at h) ∧
    orbit (Y (swap.at h)) 64=X (next.at h) := by
  constructor
  · simpa only [xp_at,yp_at] using
      meet_sound (xp swap) 64 (yp next) 0 (by decide +kernel) h
  · simpa only [xp_at,yp_at] using
      meet_sound (yp swap) 64 (xp next) 0 (by decide +kernel) h

theorem S3 (h : Nat) : 2^64*F (next.at h)=3^35*F (swap.at h) := by
  unfold F H Q next swap Prog.at
  simp only [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem descend (k h : Nat) (hk : 1≤k) : D (k+1) (swap.at h) ↔ D k (next.at h) := by
  have e : 64*(k+1)-1=64+(64*k-1) := by omega
  unfold D
  rw [and_iff_right (by omega : 1≤k+1),and_iff_right hk,e,
      ←R370Direct64Classes.oddScale _ (3^35) (F (swap.at h)) (by decide),
      ←S3,R370Direct64Classes.shift]

theorem onSwap {k i : Nat} (hk : 2≤k) (a : D k i) : i%2^64=3689476962822127493 := by
  have dv : 2^64 ∣ F i := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 64≤64*k-1)) a.2.1
  exact (R370Direct64Classes.divClass Q H 64 3689476962822127493 (by decide)
    (by decide +kernel) i).mp dv

private def x63 : Prog := ⟨630403724421153814,900567811781994726⟩
private def y63 : Prog := ⟨210134574807051271,300189270593998242⟩
private theorem beforeFirst (h : Nat) :
    orbit (X (cylinder.at h)) 63 ≠ orbit (Y (cylinder.at h)) 63 := by
  have hx : orbit (X (cylinder.at h)) 63=x63.at h := by
    simpa only [xp_at] using meet_sound (xp cylinder) 63 x63 0 (by decide +kernel) h
  have hy : orbit (Y (cylinder.at h)) 63=y63.at h := by
    simpa only [yp_at] using meet_sound (yp cylinder) 63 y63 0 (by decide +kernel) h
  rw [hx,hy]
  dsimp only [x63,y63,Prog.at]
  omega

-- A swap transports equality symmetrically. No implication about convergence is reversed.
theorem hitAndBefore (k i : Nat) (a : D k i) :
    orbit (X i) (64*k)=orbit (Y i) (64*k) ∧
    orbit (X i) (64*k-1)≠orbit (Y i) (64*k-1) := by
  induction k generalizing i with
  | zero => exact (Nat.not_succ_le_zero _ a.1).elim
  | succ k ih =>
    by_cases zero : k=0
    · subst k
      have form : i=cylinder.at (i/2^64) := by
        have E := Nat.mod_add_div i (2^64)
        rw [(firstClass i).mp a] at E
        exact E.symm
      rw [form]
      exact ⟨(xHit _).trans (yHit _).symm,beforeFirst _⟩
    · have form : i=swap.at (i/2^64) := by
        have E := Nat.mod_add_div i (2^64)
        rw [onSwap (by omega) a] at E
        exact E.symm
      let h := i/2^64
      have sub := ih (next.at h) ((descend k h (by omega)).mp (form ▸ a))
      have reduce (t : Nat) :
          orbit (X i) (64+t)=orbit (Y i) (64+t) ↔
          orbit (Y (next.at h)) t=orbit (X (next.at h)) t := by
        rw [orbit_add,orbit_add,show X i=X (swap.at h) from congrArg X form,
          show Y i=Y (swap.at h) from congrArg Y form,(S2 h).1,(S2 h).2]
      rw [show 64*(k+1)-1=64+(64*k-1) by omega,show 64*(k+1)=64+64*k by omega]
      exact ⟨(reduce _).mpr sub.1.symm,fun eq => sub.2 ((reduce _).mp eq).symm⟩

theorem S1 (k i : Nat) (a : D k i) : orbit (X i) (64*k)=orbit (Y i) (64*k) :=
  (hitAndBefore k i a).1

theorem noEarlier (k i : Nat) (a : D k i) (t : Nat) (lt : t<64*k) :
    orbit (X i) t≠orbit (Y i) t := by
  intro eq
  apply (hitAndBefore k i a).2
  rw [show 64*k-1=t+(64*k-1-t) by omega,orbit_add,orbit_add,eq]

theorem transfer (k i : Nat) (a : D k i) : Transfer i := by
  intro hx
  have h := (converges_shift (X i) (64*k)).mpr hx
  rw [S1 k i a] at h
  exact (converges_shift (Y i) (64*k)).mp h

end R370Direct64Tower
