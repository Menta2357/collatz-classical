import NexoR370OccurrencePaidClosure
namespace NexoR370Dominant47
open Pruned370 NexoReserveMinimalOneArm NexoR370OccurrenceColorPay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def N47 : Prog := ⟨47,512⟩
def S6 : Prog := ⟨6,64⟩
theorem xmeet (v : Nat) : orbit (81*S6.eval v+2) 6=23+243*v := by
  have E := trace_sound 6 (XP S6) ⟨23,243⟩ (by decide +kernel) v
  have H : (XP S6).eval v=81*S6.eval v+2 := by change 488+5184*v=81*(6+64*v)+2; omega
  exact (congrArg (fun n => orbit n 6) H.symm).trans E
theorem ymeet (v : Nat) : orbit (729*S6.eval v+20) 6=orbit (N47.eval v) 9 := by
  have E := meet_sound (YP S6) 6 N47 9 (by decide +kernel) v
  have H : (YP S6).eval v=729*S6.eval v+20 := by change 4394+46656*v=729*(6+64*v)+20; omega
  exact (congrArg (fun n => orbit n 6) H.symm).trans E
theorem transfer_excludes (v : Nat) : Transfer (27*S6.eval v) → ¬MinimalBad (N47.eval v) := by
  intro pay bad
  have H : Conv (23+243*v) := bad.2.2 _ (by omega) (by change 23+243*v<47+512*v; omega)
  have CX : Conv (3*(27*S6.eval v)+2) := by
    apply (conv_shift _ 6).mp
    have eq : 3*(27*S6.eval v)+2=81*S6.eval v+2 := by omega
    rw [eq,xmeet]
    exact H
  have CY := pay CX
  have E : 27*(27*S6.eval v)+20=729*S6.eval v+20 := by omega
  apply bad.2.1
  apply (conv_shift _ 9).mp
  rw [←ymeet,←E]
  exact (conv_shift _ 6).mpr CY
#print axioms transfer_excludes
end NexoR370Dominant47
