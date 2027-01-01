import NexoReserveMinimalOneArm
namespace NexoReserveMinimalAfterArm
open Pruned370 NexoReserveShiftedSeedRouter NexoReserveTerminalClosure NexoReserveMinimalOneArm
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def PriceAfter (p q : Prog) (t : Nat) : Prop :=
  match trace t (X q) with
  | some r => 0<r.a ∧ r.a<p.a ∧ r.d≤p.d
  | none => False
instance (p q : Prog) (t : Nat) : Decidable (PriceAfter p q t) := by
  unfold PriceAfter; split <;> infer_instance
theorem price_sound (p q : Prog) (t v : Nat) (h : PriceAfter p q t) :
    0<orbit (3*q.eval v+2) t ∧ orbit (3*q.eval v+2) t<p.eval v := by
  unfold PriceAfter at h
  split at h
  next r E =>
    have H := trace_sound t (X q) r E v
    rw [x_eval] at H
    rw [H]
    obtain ⟨hp,ha,hd⟩ := h
    have T := Nat.mul_le_mul_right v hd
    unfold Prog.eval
    omega
  next => contradiction
theorem excludeAfter (p q : Prog) (cert : Cert q) (px t s : Nat)
    (price : PriceAfter p q px) (join : meet p t (Y q) s=true) (v : Nat) :
    ¬MinimalBad (p.eval v) := by
  rintro ⟨pos,bad,small⟩
  have H := price_sound p q px v price
  have HX := (conv_shift (3*q.eval v+2) px).mp (small _ H.1 H.2)
  have HY := sound q cert v HX
  apply bad
  apply meet_conv p t (Y q) s join v
  rwa [y_eval]
def target : Prog := ⟨125435899,201326592⟩
def source : Prog := O (bank ⟨0,by decide⟩)
theorem target_excluded (v : Nat) : ¬MinimalBad (target.eval v) :=
  excludeAfter target source (bankCert ⟨0,by decide⟩) 10 10 13 (by decide +kernel) (by decide +kernel) v
theorem targetNoEarly : ∀ t : Fin 11, NoEarlyCheck target t.val := by decide +kernel
theorem target_no_early (v t : Nat) (ht : t≤10) : target.eval v≤orbit (target.eval v) t :=
  noEarlySound target t v (targetNoEarly ⟨t,by omega⟩)
#print axioms excludeAfter
#print axioms target_excluded
#print axioms target_no_early
end NexoReserveMinimalAfterArm
