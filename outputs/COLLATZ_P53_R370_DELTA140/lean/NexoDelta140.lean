import NexoUnion135
import K2Fresh137
namespace NexoDelta140
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open TerrasClock (shortcut orbit)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
theorem pair (v : Nat) (h : v%4=1) : NexoFoldBridge131.Fold v 2 := by
  change shortcut (shortcut (3*v-1))=shortcut (shortcut (9*v-1))
  have a : shortcut (3*v-1)=(3*v-1)/2 := by unfold shortcut; rw [if_neg (by omega)]
  have b : shortcut (9*v-1)=(9*v-1)/2 := by unfold shortcut; rw [if_neg (by omega)]
  rw [a,b]
  unfold shortcut
  rw [if_pos (by omega : (3*v-1)/2%2=1),if_neg (by omega : ¬ (9*v-1)/2%2=1)]
  omega
theorem hit (t : Nat) : NexoUnion135.Local (K2Fresh137.I t) := by
  have E : K2Fresh137.u t=NexoOrigin133.u (4*t) := by
    unfold K2Fresh137.u K2Fresh137.c NexoOrigin133.u
    rw [Nat.mul_comm 4 K2Period.M,Nat.mul_assoc]
  obtain ⟨r,p⟩ := K2Fresh137.unit t
  refine ⟨4*t,5335,K2Fresh137.u t,2,?_,K2Fresh137.book t,Nat.lt_trans (by decide : 0<1) p,by decide, pair _ ?_⟩
  · rw [←E]; exact K2Fresh137.book t
  · rw [Nat.mul_mod,show (3:Nat)^5335%4=3 by decide +kernel,r]
theorem delta (t : Nat) : LiveNow (K2Fresh137.I t) ∧ ¬K2Union120.Updated (K2Fresh137.I t) ∧ NexoUnion135.Local (K2Fresh137.I t) :=
  ⟨(K2Fresh137.everyFresh t).1,(K2Fresh137.everyFresh t).2,hit t⟩
theorem reduction : (∀ n : Nat, 0<n → Converges n) ↔ NexoUnion135.Remaining :=
  K2Union120.convergence_iff_remaining.trans (K2Union120.rest_iff.trans NexoUnion135.remaining_iff)
end NexoDelta140
