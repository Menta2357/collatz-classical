import Mer450
import Mer422

namespace Mer451
open TerrasClock Mer449 Mer450 Mer422

theorem headTrace (a D u n : Nat) :
    trace (a+D*(2*u)) (n+1) =
      decide (a%2=1) :: trace (shortcut a+slope a D*u) n := by
  rw [Nat.mul_left_comm D 2,Nat.add_comm n 1,Mer450.concat]
  have parity : (a+2*(D*u))%2=a%2 := by omega
  have step : orbit (a+2*(D*u)) 1 = shortcut a+slope a D*u := by
    change shortcut (a+2*(D*u)) = _
    unfold shortcut slope
    rw [parity]
    split <;> try rw [Nat.mul_assoc 3 D u]
    all_goals omega
  have first : trace (a+2*(D*u)) 1 = [decide (a%2=1)] := by
    change [decide ((a+2*(D*u))%2=1)] = _
    rw [parity]
  rw [step,first]
  rfl

theorem transport (n a D : Nat) (od : D%2=1) (g : Mer447.Word → Nat) :
    total (2^n) (fun u => g (trace (a+D*u) n)) = Mer447.total n g := by
  induction n generalizing a D g with
  | zero => simp [total,Mer447.total,Mer447.words,trace,List.range_succ]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^n),splitSum,Mer447.branch]
    have shift (i : Nat) : a+D*(2*i+1)=a+D+D*(2*i) := by
      rw [Nat.mul_succ]; omega
    simp only [shift,headTrace]
    rw [ih _ _ (slopeOdd a D od) (fun w => g (decide (a%2=1)::w)),
        ih _ _ (slopeOdd (a+D) D od) (fun w => g (decide ((a+D)%2=1)::w))]
    rcases Nat.mod_two_eq_zero_or_one a with h|h
    · simp [h,show (a+D)%2=1 by omega]
    · simp [h,show (a+D)%2=0 by omega,Nat.add_comm]

theorem mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, f i≤g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Mer422.succ,Mer422.succ]; exact Nat.add_le_add ih (h n)

theorem compare {f : Table} (hf : Bounded f) (b a D : Nat) (od : D%2=1) :
    total (2^(48*b+47)) (fun u => exceptional f (a+D*u) b) ≤
      Mer447.total (48*b+47) (Mer448.bad (cost f) b) := by
  rw [← transport _ a D od]
  exact mono _ _ _ (fun u => indicator hf (a+D*u) b)

theorem originals {f : Table} (hf : Bounded f)
    (avg : (Mer447.alphabet (cost f) 48).sum≤60*2^48)
    (b a D : Nat) (hb : 6698≤b) (od : D%2=1) :
    276520501248^b*total (2^(48*b+47)) (fun u => exceptional f (a+D*u) b) ≤
      48*276520161280^b*2^(48*b+47) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (compare hf b a D od))
    (Mer448.concentration (cost f) b hb (fun w _ => cap hf w) avg)

def high (f : Table) (b a D u : Nat) : Bool :=
  decide (25*actual f (a+D*u) (48*b+47)>1536*(48*b+47))

theorem countBound {f : Table} (hf : Bounded f)
    (avg : (Mer447.alphabet (cost f) 48).sum≤60*2^48)
    (b a D : Nat) (hb : 6698≤b) (od : D%2=1) :
    276520501248^b*count (2^(48*b+47)) (high f b a D) ≤
      48*276520161280^b*2^(48*b+47) := by
  rw [asTotal]
  simp only [high,decide_eq_true_eq]
  exact originals hf avg b a D hb od

end Mer451
