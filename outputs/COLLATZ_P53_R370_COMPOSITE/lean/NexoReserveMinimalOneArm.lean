import NexoReserveTerminalClosure
namespace NexoReserveMinimalOneArm
open Pruned370 NexoReserveShiftedSeedRouter NexoReserveTerminalClosure
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def MinimalBad (n : Nat) : Prop :=
  0<n ∧ ¬Conv n ∧ ∀ m, 0<m → m<n → Conv m
def Height (p q : Prog) : Prop := 3*q.a+2<p.a ∧ 3*q.d≤p.d
instance (p q : Prog) : Decidable (Height p q) := by unfold Height; infer_instance
theorem smaller (p q : Prog) (h : Height p q) (v : Nat) : 3*q.eval v+2<p.eval v := by
  obtain ⟨ha,hd⟩ := h
  have H := Nat.mul_le_mul_right v hd
  simp only [Nat.mul_assoc] at H
  simp only [Prog.eval,Nat.mul_add,Nat.mul_assoc]
  omega
theorem exclude (p q : Prog) (cert : Cert q) (h : Height p q) (t s : Nat)
    (join : meet p t (Y q) s=true) (v : Nat) : ¬MinimalBad (p.eval v) := by
  rintro ⟨pos,bad,small⟩
  have HX := small (3*q.eval v+2) (by omega) (smaller p q h v)
  have HY := sound q cert v HX
  apply bad
  apply meet_conv p t (Y q) s join v
  rwa [y_eval]
def reserveRoute : NexoReserveShiftedSeedRouter.Route := ⟨0,1,2613247,4194304,0,0,0,0⟩
theorem reserveGood : Good reserveRoute := by decide +kernel
def sample : Prog := ⟨7946703,12754584⟩
theorem sample_excluded (v : Nat) : ¬MinimalBad (sample.eval v) :=
  exclude sample (O reserveRoute) (.historical _ reserveGood) (by decide +kernel) 1 20 (by decide +kernel) v
def hard : Prog := ⟨167713903,268435456⟩
def hardSource : Prog := reparam (O reserveRoute) 5 9
theorem hard_excluded (v : Nat) : ¬MinimalBad (hard.eval v) :=
  exclude hard hardSource (.restrict _ 5 9 (.historical _ reserveGood))
    (by decide +kernel) 6 0 (by decide +kernel) v
def NoEarlyCheck (p : Prog) (t : Nat) : Prop :=
  match trace t p with
  | some q => p.a≤q.a ∧ p.d≤q.d
  | none => False
instance (p : Prog) (t : Nat) : Decidable (NoEarlyCheck p t) := by
  unfold NoEarlyCheck; split <;> infer_instance
theorem noEarlySound (p : Prog) (t v : Nat) (h : NoEarlyCheck p t) : p.eval v≤orbit (p.eval v) t := by
  unfold NoEarlyCheck at h
  split at h
  next q E =>
    rw [trace_sound t p q E v]
    have H := Nat.mul_le_mul_right v h.2
    unfold Prog.eval
    omega
  next => contradiction
theorem hardNoEarly : ∀ t : Fin 25, NoEarlyCheck hard t.val := by decide +kernel
theorem hard_no_early (v t : Nat) (ht : t≤24) :
    hard.eval v≤orbit (hard.eval v) t :=
  noEarlySound hard t v (hardNoEarly ⟨t,by omega⟩)
#print axioms hard_excluded
#print axioms hard_no_early
#print axioms exclude
#print axioms sample_excluded
end NexoReserveMinimalOneArm
