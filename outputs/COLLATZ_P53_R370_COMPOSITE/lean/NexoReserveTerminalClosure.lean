import NexoReserveInverseShortExamples
namespace NexoReserveTerminalClosure
open Pruned370 NexoReserveShiftedSeedRouter
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def reparam (p : Prog) (u U : Nat) : Prog := ⟨p.eval u,p.d*U⟩
theorem eval_reparam (p : Prog) (u U v : Nat) : (reparam p u U).eval v=p.eval (u+U*v) := by
  simp [reparam,Prog.eval,Nat.mul_add,Nat.mul_assoc]; omega
inductive Cert : Prog → Prop
  | historical (p : NexoReserveShiftedSeedRouter.Route) (ok : Good p) : Cert (O p)
  | restrict (p : Prog) (u U : Nat) : Cert p → Cert (reparam p u U)
  | join (p q : Prog) (tx sx ty sy : Nat) :
      Cert q →
      meet (X p) tx (X q) sx=true →
      meet (Y q) sy (Y p) ty=true → Cert p
theorem sound (p : Prog) (cert : Cert p) (v : Nat) : Transfer (p.eval v) := by
  induction cert generalizing v with
  | historical p ok => exact (R370OrbitAdapter.transfer_eq _).mpr (pay p v ok)
  | restrict p u U cert ih =>
    rw [eval_reparam]
    exact ih _
  | join p q tx sx ty sy cert hx hy ih =>
    have H := ih v
    have HX : Conv (3*p.eval v+2) → Conv (3*q.eval v+2) := by
      intro h
      have E := meet_sound (X p) tx (X q) sx hx v
      rw [x_eval,x_eval] at E
      apply (conv_shift _ sx).mp
      rw [←E]
      exact (conv_shift _ tx).mpr h
    have HY : Conv (27*q.eval v+20) → Conv (27*p.eval v+20) := by
      intro h
      have E := meet_sound (Y q) sy (Y p) ty hy v
      rw [y_eval,y_eval] at E
      apply (conv_shift _ ty).mp
      rw [←E]
      exact (conv_shift _ sy).mpr h
    exact fun h => HY (H (HX h))
theorem payCert (p : Prog) (cert : Cert p) (v : Nat) :
    CollatzCharacterBridge.CoberturaInverted.Transfer (p.eval v) :=
  (R370OrbitAdapter.transfer_eq _).mp (sound p cert v)
def bank (s : Fin 7) : NexoReserveShiftedSeedRouter.Route :=
  [NexoReserveInverseShortExamples.row0,NexoReserveInverseShortExamples.row1,
   NexoReserveInverseShortExamples.row2,NexoReserveInverseShortExamples.row3,
   NexoReserveInverseShortExamples.row4,NexoReserveInverseShortExamples.row5,
   NexoReserveInverseShortExamples.row6][s.val]'(by exact s.isLt)
theorem bankGood : ∀ s : Fin 7, Good (bank s) := by decide +kernel
theorem bankCert (s : Fin 7) : Cert (O (bank s)) := .historical _ (bankGood s)
structure Route2 where
  s : Fin 7
  a : Nat
  d : Nat
  u : Nat
  U : Nat
  tx : Nat
  sx : Nat
  ty : Nat
  sy : Nat
def O2 (p : Route2) : Prog := ⟨p.a,p.d⟩
def K2 (p : Route2) : Prog := reparam (O (bank p.s)) p.u p.U
def Good2 (p : Route2) : Prop :=
  meet (X (O2 p)) p.tx (X (K2 p)) p.sx=true ∧
  meet (Y (K2 p)) p.sy (Y (O2 p)) p.ty=true
instance (p : Route2) : Decidable (Good2 p) := by unfold Good2; infer_instance
theorem cert2 (p : Route2) (ok : Good2 p) : Cert (O2 p) := by
  exact .join _ _ p.tx p.sx p.ty p.sy (.restrict _ p.u p.U (bankCert p.s)) ok.1 ok.2
theorem pay2 (p : Route2) (ok : Good2 p) (v : Nat) :
    CollatzCharacterBridge.CoberturaInverted.Transfer ((O2 p).eval v) :=
  payCert _ (cert2 p ok) v
def first : Route2 := ⟨⟨0,by decide⟩,5486770999,17179869184,8,27,5,0,16,11⟩
theorem firstGood : Good2 first := by decide +kernel
#print axioms sound
#print axioms payCert
#print axioms bankGood
#print axioms pay2
#print axioms firstGood
end NexoReserveTerminalClosure
