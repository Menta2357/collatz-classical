import K2Assembly320
import NexoLinks66

namespace K2Old117
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open K2Origin112 (Root Below local112)
open K2Assembly320 (Other84 keep inventory)
open NexoRest51 (leftRows)
open NexoMatch42 (label)
open NexoBase43 (v)
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem extra (C : Nat → Prop) (rem : Rest (fun j => K2Golden149.Updated j ∨ C j)) :
    K2Gate.Extra C := by
  intro j live off
  by_cases a : K2Golden149.Added j
  · exact K2Golden149.pay j a
  · exact rem j live (fun u => u.elim (fun q => q.elim (fun p => off (.inl p)) a)
      (fun c => off (.inr c)))

theorem pay (C : Nat → Prop) (ph : ∀ i, C i → i%2048=1137)
    (rem : Rest (fun j => K2Golden149.Updated j ∨ C j))
    (i z : Nat) (root : Root i z) (ih : Below C i) (h : Other84 z)
    (n : Nat) (pos : 0<n) (le : n≤824) (k : keep n=true) : Transfer (label v n z) := by
  by_cases hp : n∈K2Paid458.positions
  · exact NexoBase43.paid n hp z
  by_cases b : n∈K2Pending112.B
  · exact K2Pending112.pendingPay z (local112 ph (extra C rem) root ih) n b
  have nt : n∈K2Pending112.T :=
    (K2Pending112.memT n).mpr ⟨pos,le,hp,fun e => b ((K2Pending112.memB n).mpr e)⟩
  by_cases c : n∈K2Cone10.rows
  · exact K2Cone10.transfer C ph rem i z root ih n c
  have l : n∈leftRows := List.mem_filter.mpr ⟨nt,decide_eq_true c⟩
  apply h.2 n
  rw [←inventory.2.2.2]
  exact List.mem_filter.mpr ⟨l,k⟩

theorem step (C : Nat → Prop) (ph : ∀ i, C i → i%2048=1137)
    (rem : Rest (fun j => K2Golden149.Updated j ∨ C j))
    (i z : Nat) (root : K2Origin112.Root i z) (ih : K2Origin112.Below C i)
    (h : K2Assembly320.Other84 z) : Transfer i :=
  K2Assembly320.assemble i z root
    (K2Assembly320.start NexoLinks66.links z (pay C ph rem i z root ih h)) h.1
end K2Old117
