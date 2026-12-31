import NexoJoint49c
namespace NexoAffine107
open K2Period NexoMatch42 NexoPhysical44
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut orbit_add)
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
def c := (r+M)/2
def u (t : Nat) := c+4*M*t
def q (t : Nat) := 1+8*t
def w (t : Nat) := 2^64*q t+14554241653716343095
def idxA (n t : Nat) := (src n).1*w t+(src n).2
theorem book (t : Nat) : 2*u t=M*q t+r := by
  have E : 2*c=M+r := by decide +kernel
  unfold u q
  rw [Nat.mul_add,E]
  ring
theorem physical (n t : Nat) (hn : n<824) :
    orbit (X (idxA n t)) (ticks n) = Y (label w (n+1) t) := by
  have ok := List.all_eq_true.mp NexoChain45.full n (List.mem_range'.mpr ⟨n, hn, by simp⟩)
  simp only [valid, decide_eq_true_eq] at ok
  exact NexoPhysical44.lift (src n) (row (n+1)) (ticks n) _ (w t) ok.1 ok.2.1 ok.2.2
theorem terminal (t : Nat) : X (idxA 824 t)=2^65*u t := by
  have a : 3*(src 824).1=M := by decide +kernel
  have b : M*14554241653716343095 + (3*(src 824).2+2)=r*2^64 := by decide +kernel
  have h : 2^65*u t=2^64*(2*u t) := by rw [← Nat.mul_assoc];rfl
  unfold X idxA w
  rw [Nat.mul_add, ← Nat.mul_assoc, a, Nat.mul_add M, Nat.add_assoc, Nat.add_assoc, b,h,book]
  ring
private theorem first (j a : Nat) (h : 9*j+7=2*a) :
    shortcut (3*j+2)=a := by
  unfold shortcut
  rw [if_pos (by omega)]
  omega
theorem anchor (i t : Nat) (h : 9*i+7=2^5336*u t) :
    Converges (X i) ↔ Converges (X (idxA 824 t)) := by
  have h1 : orbit (X i) 1=2^5335*u t := first i _ (by rw [← Nat.mul_assoc];exact h)
  have h2 : orbit (X i) (1+5335)=u t := by rw [orbit_add,h1,NexoJ47.evens]
  rw [terminal,←converges_shift (X i) (1+5335),h2,←converges_shift (2^65*u t) 65,NexoJ47.evens]
theorem chain (t : Nat) (ht : Converges (X (idxA 824 t)))
    (pay : ∀ n : Nat, 0<n → n≤824 → Transfer (label w n t)) :
    Converges (X (idxA 0 t)) := by
  have aux : ∀ k n : Nat, n+k=824 → Converges (X (idxA n t)) := by
    intro k
    induction k with
    | zero => intro n hn; rw [show n=824 by omega];exact ht
    | succ k ih =>
      intro n hn
      have prev := ih (n+1) (by omega)
      have nxt : idxA (n+1) t = label w (n+1) t := by simp [idxA,src,label]
      rw [nxt] at prev
      apply (converges_shift _ (ticks n)).mp
      rw [physical n t (by omega)]
      exact pay _ (by omega) (by omega) prev
  exact aux 824 0 rfl
end NexoAffine107
