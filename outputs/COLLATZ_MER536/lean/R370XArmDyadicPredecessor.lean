import R370RegionNineSixteenths
namespace R370XArmDyadicPredecessor
open R370GlobalLeastHard R370RegionNineSixteenths
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)
set_option maxHeartbeats 1500000

theorem evenRun (b n : Nat) : orbit (2^b*n) b=n := by
  induction b with
  | zero => simp [orbit]
  | succ b ih =>
    rw [show b+1=1+b by omega,orbit_add]
    change orbit (shortcut (2^(1+b)*n)) b=n
    rw [show 1+b=b+1 by omega]
    have e : 2^(b+1)*n=2*(2^b*n) := by rw [pow_succ]; ac_rfl
    have s := shortcut_even (x:=2^(b+1)*n) (by omega)
    rw [e] at s
    have f : shortcut (2^(b+1)*n)=2^b*n := by rw [e]; omega
    rw [f]
    exact ih

theorem fromSource (i k b : Nat) (sm : ∀j<i,¬Hard j) (ki : k<i)
    (hy : Y k=2^b*(2*i+1)) (xc : Converges (X k)) :
    Converges (X i) := by
  classical
  have yc := joinedTransfer k (not_not.mp (sm k ki)) xc
  have p := evenRun b (2*i+1)
  rw [←hy] at p
  have y := (converges_shift (Y k) b).mpr yc
  rw [p] at y
  have o := shortcut_odd (x:=2*i+1) (by omega)
  have f : orbit (2*i+1) 1=X i := by
    change shortcut (2*i+1)=X i
    unfold X
    omega
  have z := (converges_shift (2*i+1) 1).mpr y
  rwa [f] at z

theorem guard23 (v : Nat) (sm : ∀j<23+27*v,¬Hard j) :
    Converges (X (23+27*v)) := by
  apply fromSource _ (1+2*v) 0 sm (by omega)
  · unfold Y; simp; omega
  · apply regionNineSixteenths _ sm <;> unfold X <;> omega

theorem guard18 (v : Nat) (sm : ∀j<18+27*v,¬Hard j) :
    Converges (X (18+27*v)) := by
  apply fromSource _ (2+4*v) 1 sm (by omega)
  · unfold Y; simp; omega
  · apply regionNineSixteenths _ sm <;> unfold X <;> omega

theorem guard2 (v : Nat) (sm : ∀j<2+27*v,¬Hard j) :
    Converges (X (2+27*v)) := by
  apply fromSource _ (8*v) 2 sm (by omega)
  · unfold Y; simp; omega
  · apply regionNineSixteenths _ sm <;> unfold X <;> omega

theorem guard21 (v : Nat) (sm : ∀j<21+27*v,¬Hard j) :
    Converges (X (21+27*v)) := by
  apply fromSource _ (12+16*v) 3 sm (by omega)
  · unfold Y; simp; omega
  · have h : X (12+16*v)=2*(19+24*v) := by unfold X; omega
    have p : orbit (X (12+16*v)) 1=19+24*v := by rw [h]; simpa using evenRun 1 (19+24*v)
    apply (converges_shift (X (12+16*v)) 1).mp
    rw [p]
    apply regionNineSixteenths _ sm <;> omega
end R370XArmDyadicPredecessor
