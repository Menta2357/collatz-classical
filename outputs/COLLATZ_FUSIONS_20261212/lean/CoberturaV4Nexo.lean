import CoberturaV4Mod256
import NexoRegion

namespace CollatzCharacterBridge.CoberturaV4Nexo

open CoberturaV4Kernel

/-- V4 now uses only the forward transfers at smaller indices. -/
theorem residue_convergesRight {v : Nat} (residue : v % 256 = 4) (ih : IH v) :
    C (Y v) :=
  CoberturaV4Mod256.residue_convergesRight residue ih (NexoRegion.ih_implies_region ih)

theorem residue_transfer {v : Nat} (residue : v % 256 = 4) (ih : IH v) :
    Transfer v :=
  fun _ => residue_convergesRight residue ih

/-- The original transfer at every index is equivalent to convergence
of all positive starts in the same shortcut map. -/
theorem all_transfers_iff_positive_convergence :
    (∀ v : Nat, Transfer v) ↔ (∀ n : Nat, 0 < n → C n) := by
  constructor
  · intro transfers n positive
    exact NexoRegion.converges_of_le (v:=171*(n+1))
      (fun t _ => transfers t) n positive (Nat.le_refl _)
  · intro converges v _
    apply converges (Y v)
    change 0<27*v+20
    omega

end CollatzCharacterBridge.CoberturaV4Nexo
