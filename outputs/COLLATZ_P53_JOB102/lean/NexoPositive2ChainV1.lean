import NexoPositive2PaidV1
namespace Positive2Chain
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open Positive2Physical Positive2Paid
set_option maxHeartbeats 6000000
def can (c u : Nat) : Nat := point (c%2) (c/2) u
def e (c : Nat) : Nat := (c-29)%2
def f (c : Nat) : Nat := (c-29)/2
def src (k : Bool) (c u : Nat) : Nat := J k (e c) (f c) u
theorem upStep (A c u : Nat) (hc : 35≤c)
    (bound : 4096*(2*src false c u+1)<729*(2*A+1)) (get : Get A) :
    Converges (can c u) → Converges (can (c+1) u) := by
  apply Positive2Paid.up A (e c) (f c) u (c%2) (c/2) ((c+1)%2) ((c+1)/2) (by unfold f;omega) _ _ bound get
  all_goals unfold e f;omega
theorem downStep (A c u : Nat) (hc : 35≤c)
    (bound : 4096*(2*src true c u+1)<729*(2*A+1)) (get : Get A) :
    Converges (can c u) → Converges (can (c-1) u) := by
  apply Positive2Paid.down A (e c) (f c) u (c%2) (c/2) ((c-1)%2) ((c-1)/2) (by unfold f;omega) _ _ bound get
  all_goals unfold e f;omega
theorem upChain (A c m u : Nat) (hc : 35≤c)
    (B : ∀ q, q<m → 4096*(2*src false (c+q) u+1)<729*(2*A+1))
    (get : Get A) : Converges (can c u) → Converges (can (c+m) u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro H
    exact upStep A (c+m) u (by omega) (B m (by omega)) get (ih (fun q hq => B q (by omega)) H)
theorem downChain (A c m u : Nat) (hc : 35+m≤c)
    (B : ∀ q, q<m → 4096*(2*src true (c-q) u+1)<729*(2*A+1))
    (get : Get A) : Converges (can c u) → Converges (can (c-m) u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro H
    have H0 := ih (by omega) (fun q hq => B q (by omega)) H
    have H1 := downStep A (c-m) u (by omega) (B m (by omega)) get H0
    simpa only [show c-m-1=c-(m+1) by omega] using H1
theorem srcBound (k : Bool) (c u F : Nat) (h : f c≤F) :
    src k c u ≤ 187+2^31*3^F*u := by
  have E : e c≤1 := by unfold e;omega
  have P : 2^(e c)≤2^1 := Nat.pow_le_pow_right (by decide : 0<2) E
  have Q : 3^(f c)≤3^F := Nat.pow_le_pow_right (by decide : 0<3) h
  have H := Nat.mul_le_mul_right u (Nat.mul_le_mul P Q)
  have H2 := Nat.mul_le_mul_left (2^30) H
  have HC : Positive2Admit.center k≤187 := by cases k <;> decide
  unfold src Positive2Paid.J source
  rw [show 2^30*(2^1*3^F*u)=2^31*3^F*u by
       rw [show 2^31=2^30*2^1 by decide];ac_rfl] at H2
  omega
#print axioms upChain
#print axioms downChain
#print axioms srcBound
end Positive2Chain
